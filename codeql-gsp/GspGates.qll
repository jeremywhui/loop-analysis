/**
 * GspGates — export the *gates* on every GSP taint path as typed S-expressions so
 * an external generator (gen_gates.py) can turn them into Z3 constraints.
 *
 * For each finding (source PathNode, sink PathNode) of a flow configuration this
 * emits four relations (as query predicates, decoded from BQRS by gen_gates.py):
 *
 *   gate_findings(fid, sinkLoc, srcLoc, srcField, kind, value, bound)
 *       the sink value as an S-expr, and its static bound (array length / dest
 *       buffer bytes) when the type system knows it ("" otherwise).
 *   gate_guards(fid, guardLoc, polarity, expr)
 *       every GuardCondition that controls the basic block of some node on the
 *       path, with the polarity under which the path is taken.
 *   gate_links(fid, paramUse, argument)
 *       interprocedural argument -> parameter equalities along the path.
 *   gate_defs(sym, kind, value)
 *       SSA definitions ("def") and phi inputs ("phi") for every local symbol the
 *       above mention, transitively. Locals are keyed by SSA definition, so a
 *       variable at the guard and at the sink is the same Z3 symbol only when it
 *       really is the same value.
 *
 * S-expression grammar (every node carries `W S`: bit width, s|u|b signedness):
 *   (const W S n) (sym W S "key") (cast W S x) (bin "op" W S a b) (un "op" W S a)
 *   (cond W S c a b) (call W S "name" "loc" args...) (opaque W S "key")
 * Anything not modelled precisely (pointer arithmetic, array reads, assignments
 * used as values, floats, ...) becomes `opaque`: a fresh free variable, which is a
 * sound over-approximation for reachability.
 */

import cpp
import semmle.code.cpp.dataflow.new.TaintTracking
import semmle.code.cpp.controlflow.Guards
import semmle.code.cpp.controlflow.SSA

/* ------------------------------------------------------------ type helpers */

private int bitsOf(Type t) {
  exists(Type u | u = t.getUnspecifiedType() |
    (
      u instanceof IntegralType or
      u instanceof Enum or
      u instanceof PointerType
    ) and
    result = u.getSize() * 8
  )
}

private string sgnOf(Type t) {
  if t.getUnspecifiedType() instanceof BoolType
  then result = "b"
  else
    if t.getUnspecifiedType().(IntegralType).isSigned()
    then result = "s"
    else result = "u"
}

/** "W S" for a scalar type; "0 u" for anything else. */
private string tyOf(Type t) {
  if exists(bitsOf(t)) then result = bitsOf(t) + " " + sgnOf(t) else result = "0 u"
}

private string locStr(Location l) {
  result = l.getFile().getRelativePath() + ":" + l.getStartLine() + ":" + l.getStartColumn()
}

bindingset[s]
private string q(string s) { result = "\"" + s.replaceAll("\"", "'") + "\"" }

private string fnName(Element e) {
  if exists(e.(Expr).getEnclosingFunction())
  then result = e.(Expr).getEnclosingFunction().getName()
  else result = "?"
}

private predicate isIntConst(Expr e) {
  e.isConstant() and exists(bitsOf(e.getType())) and e.getValue().regexpMatch("-?[0-9]+")
}

private string ssaKey(SsaDefinition d, StackVariable v) {
  (exists(d.getAUse(v)) or exists(SsaDefinition p | p.getAPhiInput(v) = d)) and
  exists(string tag | if d.isPhiNode(v) then tag = "phi" else tag = "def" |
    result =
      v.getFunction().getName() + "::" + v.getName() + "#" + tag + "@" +
        d.getLocation().getStartLine() + ":" + d.getLocation().getStartColumn()
  )
}

private string ssaSym(SsaDefinition d, StackVariable v) {
  result = "(sym " + tyOf(v.getType()) + " " + q(ssaKey(d, v)) + ")"
}

/** A stable textual key for the object a field is read from: `pMQI->pCmdQueueElement`. */
private string qualKey(Expr qual) {
  if qual instanceof Conversion
  then result = qualKey(qual.(Conversion).getExpr())
  else
    if qual instanceof VariableAccess and not qual instanceof FieldAccess
    then result = qual.(VariableAccess).getTarget().getName()
    else
      if qual instanceof FieldAccess
      then result = fieldKey(qual)
      else
        if qual instanceof PointerDereferenceExpr
        then result = "*" + qualKey(qual.(PointerDereferenceExpr).getOperand())
        else result = "?" + locStr(qual.getLocation())
}

private string fieldKey(FieldAccess fa) {
  if exists(fa.getQualifier())
  then result = qualKey(fa.getQualifier()) + "->" + fa.getTarget().getName()
  else result = fa.getTarget().getName()
}

/** `n` executes inside some loop (body, condition or update), i.e. may run many times. */
private predicate inLoop(ControlFlowNode n) {
  exists(Loop l |
    n.(Expr).getEnclosingStmt().getParentStmt*() = l.getStmt() or
    n.(Stmt).getParentStmt*() = l.getStmt() or
    n = l.getCondition().getAChild*() or
    n = l.(ForStmt).getUpdate().getAChild*()
  )
}

/** A struct's name; anonymous `typedef struct { } T;` structs are named by their typedef. */
private string structName(Class s) {
  if s.getName().matches("(unnamed%") and exists(TypedefType t | t.getBaseType() = s)
  then result = min(TypedefType t | t.getBaseType() = s | t.getName())
  else result = s.getName()
}

/* ------------------------------------------------- per-configuration export */

module GateExport<DataFlow::ConfigSig C> {
  private module F = TaintTracking::Global<C>;

  private class PN = F::PathNode;

  private string fid(PN src, PN snk) {
    F::flowPath(src, snk) and
    result = locStr(snk.getNode().getLocation()) + "<-" + locStr(src.getNode().getLocation())
  }

  private predicate onPath(PN src, PN n, PN snk) {
    F::flowPath(src, snk) and src.getASuccessor*() = n and n.getASuccessor*() = snk
  }

  private Expr nodeExpr(PN n) {
    result = n.getNode().asExpr() or result = n.getNode().asIndirectExpr()
  }

  private predicate gateOf(PN src, PN snk, GuardCondition g, boolean pol) {
    exists(PN n | onPath(src, n, snk) | g.controls(nodeExpr(n).getBasicBlock(), pol))
  }

  /** arg (caller) -> b (parameter node) -> use (read of that parameter in the callee). */
  private predicate linkOf(PN src, PN snk, Expr use, Expr arg) {
    exists(PN a, PN b, PN c, Parameter p |
      onPath(src, a, snk) and
      a.getASuccessor() = b and
      b.getASuccessor() = c and
      onPath(src, c, snk) and
      b.getNode().asParameter() = p and
      use = c.getNode().asExpr() and
      use.(VariableAccess).getTarget() = p and
      arg = a.getNode().asExpr()
    )
  }

  /* --- sink classification --- */
  private predicate sinkInfo(PN snk, string kind, string bound) {
    exists(Expr e | e = snk.getNode().asExpr() |
      exists(ArrayExpr ae | ae.getArrayOffset() = e |
        kind = "index" and
        if exists(ae.getArrayBase().getUnspecifiedType().(ArrayType).getArraySize())
        then bound = ae.getArrayBase().getUnspecifiedType().(ArrayType).getArraySize().toString()
        else bound = ""
      )
      or
      not exists(ArrayExpr ae | ae.getArrayOffset() = e) and
      exists(FunctionCall fc | e = fc.getAnArgument() |
        kind = "call:" + fc.getTarget().getName() and
        exists(Expr dst | dst = fc.getArgument(0).getUnconverted() |
          if
            fc.getTarget().getName().regexpMatch("(?i).*(memcpy|memmove|memset|mem_copy|mem_set|MemCopy|MemSet).*") and
            exists(destArray(dst).getSize())
          then bound = destArray(dst).getSize().toString()
          else bound = ""
        )
      )
      or
      not exists(ArrayExpr ae | ae.getArrayOffset() = e) and
      not exists(FunctionCall fc | e = fc.getAnArgument()) and
      kind = "loopbound" and
      bound = ""
    )
  }

  private ArrayType destArray(Expr dst) {
    result = dst.getUnspecifiedType()
    or
    result = dst.(AddressOfExpr).getOperand().getUnspecifiedType()
  }

  /* --- which expressions need rendering --- */
  private predicate rootExpr(Expr e) {
    exists(GuardCondition g | gateOf(_, _, g, _) and e = g)
    or
    exists(PN snk | F::flowPath(_, snk) and e = snk.getNode().asExpr())
    or
    linkOf(_, _, e, _)
    or
    linkOf(_, _, _, e)
    or
    exists(SsaDefinition d, StackVariable v | relevantDef(d, v) and e = d.getDefiningValue(v))
  }

  private predicate relevant(Expr e) {
    rootExpr(e)
    or
    exists(Expr p | relevant(p) |
      e = p.getAChild() or e = p.getConversion() or e = p.(Conversion).getExpr()
    )
  }

  private predicate relevantDef(SsaDefinition d, StackVariable v) {
    exists(VariableAccess va | relevant(va) and va = d.getAUse(v))
    or
    exists(SsaDefinition phi | relevantDef(phi, v) and d = phi.getAPhiInput(v))
    or
    exists(SsaDefinition later, AddressOfExpr ao |
      relevantDef(later, v) and
      ao = later.getDefinition() and
      d.getAUse(v) = ao.getOperand()
    )
  }

  /* --- the renderer --- */
  private string sxc(Expr e) { result = sx(e.getFullyConverted()) }

  private string opq(Expr e) {
    result = "(opaque " + tyOf(e.getType()) + " " + q(fnName(e) + "@" + locStr(e.getLocation())) + ")"
  }

  private string args(FunctionCall c, int i) {
    relevant(c) and i = c.getNumberOfArguments() and result = ""
    or
    relevant(c) and
    i in [0 .. c.getNumberOfArguments() - 1] and
    result = " " + sxc(c.getArgument(i)) + args(c, i + 1)
  }

  string sx(Expr e) {
    relevant(e) and
    exists(string ty | ty = tyOf(e.getType()) |
      if isIntConst(e)
      then result = "(const " + ty + " " + e.getValue() + ")"
      else
        if not exists(bitsOf(e.getType()))
        then result = opq(e)
        else
          if e instanceof Conversion
          then result = "(cast " + ty + " " + sx(e.(Conversion).getExpr()) + ")"
          else
            if e instanceof Assignment or e instanceof CrementOperation
            then result = opq(e)
            else
              if e instanceof FieldAccess
              then result = "(sym " + ty + " " + q("F:" + fnName(e) + ":" + fieldKey(e)) + ")"
              else
                if e instanceof VariableAccess
                then
                  if exists(SsaDefinition d, StackVariable v | e = d.getAUse(v))
                  then
                    exists(SsaDefinition d, StackVariable v | e = d.getAUse(v) |
                      result = ssaSym(d, v)
                    )
                  else
                    if e.(VariableAccess).getTarget() instanceof GlobalOrNamespaceVariable
                    then
                      result =
                        "(sym " + ty + " " + q("G:" + e.(VariableAccess).getTarget().getName()) +
                          ")"
                    else result = opq(e)
                else
                  if e instanceof BinaryOperation
                  then
                    if e.getUnspecifiedType() instanceof PointerType
                    then result = opq(e)
                    else
                      result =
                        "(bin " + q(e.(BinaryOperation).getOperator()) + " " + ty + " " +
                          sxc(e.(BinaryOperation).getLeftOperand()) + " " +
                          sxc(e.(BinaryOperation).getRightOperand()) + ")"
                  else
                    if
                      e instanceof UnaryOperation and
                      e.(UnaryOperation).getOperator() = ["!", "-", "~", "+"]
                    then
                      result =
                        "(un " + q(e.(UnaryOperation).getOperator()) + " " + ty + " " +
                          sxc(e.(UnaryOperation).getOperand()) + ")"
                    else
                      if e instanceof ConditionalExpr
                      then
                        result =
                          "(cond " + ty + " " + sxc(e.(ConditionalExpr).getCondition()) + " " +
                            sxc(e.(ConditionalExpr).getThen()) + " " +
                            sxc(e.(ConditionalExpr).getElse()) + ")"
                      else
                        if
                          e instanceof FunctionCall and
                          e.(FunctionCall).getTarget().getName() = "__builtin_expect"
                        then result = "(cast " + ty + " " + sxc(e.(FunctionCall).getArgument(0)) + ")"
                        else
                          if e instanceof FunctionCall
                          then
                            result =
                              "(call " + ty + " " + q(e.(FunctionCall).getTarget().getName()) + " " +
                                q(locStr(e.getLocation())) + args(e, 0) + ")"
                          else result = opq(e)
    )
  }

  /* --- exported relations --- */
  query predicate gate_findings(
    string id, string sinkLoc, string srcLoc, string srcField, string kind, string value,
    string bound
  ) {
    exists(PN src, PN snk |
      id = fid(src, snk) and
      sinkLoc = locStr(snk.getNode().getLocation()) and
      srcLoc = locStr(src.getNode().getLocation()) and
      (
        if exists(src.getNode().asExpr().(FieldAccess))
        then srcField = fieldKey(src.getNode().asExpr())
        else srcField = src.getNode().toString()
      ) and
      sinkInfo(snk, kind, bound) and
      value = sxc(snk.getNode().asExpr())
    )
  }

  query predicate gate_guards(
    string id, string nodeLoc, string guardLoc, boolean polarity, string expr
  ) {
    exists(PN src, PN snk, PN n, GuardCondition g |
      id = fid(src, snk) and
      onPath(src, n, snk) and
      g.controls(nodeExpr(n).getBasicBlock(), polarity) and
      nodeLoc = locStr(nodeExpr(n).getLocation()) and
      guardLoc = locStr(g.getLocation()) and
      expr = sx(g.(Expr))
    )
  }

  query predicate gate_links(
    string id, string useLoc, string paramUse, string argLoc, string argument
  ) {
    exists(PN src, PN snk, Expr use, Expr arg |
      id = fid(src, snk) and
      linkOf(src, snk, use, arg) and
      useLoc = locStr(use.getLocation()) and
      argLoc = locStr(arg.getLocation()) and
      paramUse = sx(use) and
      argument = sxc(arg)
    )
  }

  query predicate gate_defs(string sym, boolean loopVariant, string kind, string value) {
    exists(SsaDefinition d, StackVariable v | relevantDef(d, v) and sym = ssaKey(d, v) |
      (if inLoop(d) then loopVariant = true else loopVariant = false) and
      (
        kind = "def" and value = sxc(d.getDefiningValue(v))
        or
        kind = "phi" and value = ssaSym(d.getAPhiInput(v), v)
        or
        not d.isPhiNode(v) and
        not exists(d.getDefiningValue(v)) and
        (
          if d.definedByParameter(v.(Parameter))
          then kind = "param" and value = v.getName()
          else (
            if exists(FunctionCall fc | fc.getAnArgument() = d.getDefinition())
            then
              exists(FunctionCall fc | fc.getAnArgument() = d.getDefinition() |
                kind = "havoc" and
                value = "out-param of " + fc.getTarget().getName() + "() @" + locStr(fc.getLocation())
                or
                // the value before the call, for the "out-param passes through" check
                kind = "outparam" and
                exists(SsaDefinition prior |
                  prior.getAUse(v) = d.getDefinition().(AddressOfExpr).getOperand() and
                  value = ssaSym(prior, v)
                )
              )
            else (
              kind = "havoc" and
              value = d.getDefinition().toString() + " @" + locStr(d.getLocation())
            )
          )
        )
      )
    )
  }

  /* --- metadata for seed generation (gen_gates.py -> seeds.json -> syz-gateseed) --- */

  /**
   * Every field symbol `sx` emits ("F:fn:path"), with the C struct that declares the
   * field, so a Z3 value for the symbol can be written into the matching syzkaller
   * struct. Kernel-state fields are exported too; the seed tool drops any whose
   * struct has no syzkaller counterpart.
   */
  query predicate gate_fields(string key, string cType, string field, int offset, int bits) {
    exists(FieldAccess fa |
      relevant(fa) and
      bits = bitsOf(fa.getType()) and
      key = "F:" + fnName(fa) + ":" + fieldKey(fa) and
      cType = structName(fa.getTarget().getDeclaringType()) and
      field = fa.getTarget().getName() and
      offset = fa.getTarget().getByteOffset()
    )
  }

  /**
   * The member list of every struct `gate_fields` names, plus the RPC message
   * header (the event number lives there). The seed tool matches a C struct to a
   * syzkaller struct by these names.
   */
  query predicate gate_struct_fields(string cType, string field, int offset) {
    exists(Class s, Field f |
      (
        exists(FieldAccess fa | relevant(fa) and fa.getTarget().getDeclaringType() = s)
        or
        s.getName().regexpMatch("rpc_message_header_v.*|GSP_MSG_QUEUE_ELEMENT")
      ) and
      cType = structName(s) and
      f = s.getAField() and
      field = f.getName() and
      offset = f.getByteOffset()
    )
  }

  /**
   * The GSP event numbers that route to a finding's source: a `case` of a switch in
   * _kgspProcessRpcEvent whose body calls a function that (transitively) contains
   * the source. Findings on non-event paths (command responses, queue headers) have
   * no route.
   */
  query predicate gate_routes(string id, string eventValue, string eventName, string handler) {
    exists(PN src, PN snk, SwitchCase sc, FunctionCall hc |
      id = fid(src, snk) and
      sc.getEnclosingFunction().getName() = "_kgspProcessRpcEvent" and
      hc.getEnclosingStmt() = sc.getAStmt() and
      hc.getTarget().calls*(nodeExpr(src).getEnclosingFunction()) and
      eventValue = sc.getExpr().getValue() and
      eventName = sc.getExpr().toString() and
      handler = hc.getTarget().getName()
    )
  }
}
