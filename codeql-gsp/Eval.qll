/**
 * A small constant evaluator for the GSP message-queue setup code, so the layout export
 * computes queue sizes and header offsets from the source instead of from formulas
 * transcribed into gen_layout.py.
 *
 * Scope: straight-line integer arithmetic in message_queue_cpu.c and msgq.c. A read of a
 * variable or field resolves to the last assignment before it (by source position) in
 * the same function whose enclosing `if` branches are taken under the assumptions
 * below; a field with no such assignment in the reading function resolves to its single
 * live assignment anywhere in scope. Parameters of msgqTxCreate are bound to the
 * arguments of its call in message_queue_cpu.c. Loops and early returns are not
 * modelled: the evaluation follows the path on which every function succeeds.
 *
 * Values are QL ints (32-bit signed); queue sizes and offsets here are far below 2^31.
 * Fields are keyed by declaration, not by object: `a->f` and `b->f` share a value.
 *
 * Layered so the recursion is monotonic: cond (assumptions only) -> liveDef/reachingDef
 * (positions only) -> ev.
 */

import cpp

/** Files whose code the evaluator follows. */
predicate inScope(Element e) {
  e.getFile().getBaseName() = ["message_queue_cpu.c", "msgq.c"]
}

/**
 * Runtime facts the source cannot decide. Every branch the evaluator resolves on
 * something other than a constant goes through one of these; layout.md lists them.
 */
predicate assumeMacro(string macro, int value, string why) {
  macro = "IS_SILICON" and
  value = 1 and
  why = "the driver runs on a real GPU (not an emulator or simulator), so the command queue has its default size"
}

predicate assumeCall(string fn, int value, string why) {
  fn = "osReadRegistryDword" and
  value = 1 and
  why = "RmGspStatusQueueSize is not set (the registry read fails), so the status queue has its default size"
}

/**
 * The status queue is created by the GSP firmware, not by this driver: msgqRxLink
 * (msgq.c) only checks its header. Its layout is evaluated as the driver's own
 * msgqTxCreate call with size = statusQueueSize.
 */
predicate assumeStatusQueue(string why) {
  why = "the GSP creates the status queue like the driver's command queue (msgqTxCreate with the same msgSize and alignments, size = statusQueueSize); msgqRxLink only checks the result"
}

private predicate assumedMacroExpr(Expr e, int value) {
  exists(MacroInvocation mi | mi.getExpr() = e and assumeMacro(mi.getMacroName(), value, _))
}

/** 1/0 for a branch condition, using constants and the assumptions only. */
int cond(Expr e) {
  inScope(e) and
  (
    assumedMacroExpr(e, result)
    or
    not assumedMacroExpr(e, _) and
    (
      result = e.getValue().toInt()
      or
      not exists(e.getValue()) and
      (
        assumeCall(e.(FunctionCall).getTarget().getName(), result, _)
        or
        result = cond(e.(Conversion).getExpr())
        or
        exists(int a, int b |
          a = cond(e.(EQExpr).getLeftOperand()) and b = cond(e.(EQExpr).getRightOperand())
        |
          a = b and result = 1
          or
          a != b and result = 0
        )
        or
        exists(int a, int b |
          a = cond(e.(NEExpr).getLeftOperand()) and b = cond(e.(NEExpr).getRightOperand())
        |
          a != b and result = 1
          or
          a = b and result = 0
        )
        or
        exists(int a | a = cond(e.(NotExpr).getOperand()) |
          a = 0 and result = 1
          or
          a != 0 and result = 0
        )
      )
    )
  )
}

/** Every `if` around `st` takes the branch `st` is in, under the assumptions. */
predicate liveStmt(Stmt st) {
  inScope(st) and
  forall(IfStmt s | st.getParentStmt+() = s |
    st.getParentStmt*() = s.getThen() and cond(s.getCondition()) != 0
    or
    st.getParentStmt*() = s.getElse() and cond(s.getCondition()) = 0
  )
}

/** An assignment or initializer in `f` that writes `v`, on the assumed path. */
predicate liveDef(Element d, Variable v, Function f) {
  exists(Assignment a | d = a |
    v = a.getLValue().(VariableAccess).getTarget() and
    f = a.getEnclosingFunction() and
    liveStmt(a.getEnclosingStmt())
  )
  or
  exists(Initializer i | d = i |
    v = i.getDeclaration() and
    f = i.getExpr().getEnclosingFunction() and
    liveStmt(i.getExpr().getEnclosingStmt())
  )
}

int startPos(Locatable l) {
  exists(Location loc | loc = l.getLocation() |
    result = loc.getStartLine() * 1000 + loc.getStartColumn()
  )
}

int endPos(Locatable l) {
  exists(Location loc | loc = l.getLocation() | result = loc.getEndLine() * 1000 + loc.getEndColumn())
}

/** The live write of `u`'s variable that `u` reads: the last one that ends before it. */
Element reachingDef(VariableAccess u) {
  inScope(u) and
  exists(Variable v, Function f | v = u.getTarget() and f = u.getEnclosingFunction() |
    result =
      max(Element d, int p | liveDef(d, v, f) and p = endPos(d) and p < startPos(u) | d order by p)
  )
}

/** The single live write of `fld` in scope, for a read in a function that has none. */
Element onlyDef(Field fld) {
  liveDef(result, fld, _) and
  inScope(result) and
  strictcount(Element d | liveDef(d, fld, _) and inScope(d)) = 1
}

/** msgqTxCreate's call in the driver: the command queue. */
predicate txCreateCall(FunctionCall c) {
  c.getTarget().getName() = "msgqTxCreate" and
  c.getFile().getBaseName() = "message_queue_cpu.c"
}

/** Evaluation contexts: no bindings, or msgqTxCreate's parameters for one queue. */
string ctxName() { result = ["top", "cmd", "status"] }

int paramValue(Parameter p, string ctx) {
  exists(FunctionCall c, int i | txCreateCall(c) and p = c.getTarget().getParameter(i) |
    ctx = "cmd" and result = ev(c.getArgument(i), "top")
    or
    ctx = "status" and
    (
      if p.getName() = "size"
      then
        exists(Field q | q.getName() = "statusQueueSize" and result = evalDef(onlyDef(q), "top"))
      else result = ev(c.getArgument(i), "top")
    )
  )
}

int ev(Expr e, string ctx) {
  inScope(e) and
  ctx = ctxName() and
  (
    assumedMacroExpr(e, result)
    or
    not assumedMacroExpr(e, _) and
    (
      result = e.getValue().toInt()
      or
      not exists(e.getValue()) and
      (
        result = ev(e.(Conversion).getExpr(), ctx)
        or
        result = ev(e.(AddExpr).getLeftOperand(), ctx) + ev(e.(AddExpr).getRightOperand(), ctx)
        or
        result = ev(e.(SubExpr).getLeftOperand(), ctx) - ev(e.(SubExpr).getRightOperand(), ctx)
        or
        result = ev(e.(MulExpr).getLeftOperand(), ctx) * ev(e.(MulExpr).getRightOperand(), ctx)
        or
        exists(int b | b = ev(e.(DivExpr).getRightOperand(), ctx) and b != 0 |
          result = ev(e.(DivExpr).getLeftOperand(), ctx) / b
        )
        or
        result =
          ev(e.(LShiftExpr).getLeftOperand(), ctx)
              .bitShiftLeft(ev(e.(LShiftExpr).getRightOperand(), ctx))
        or
        result =
          ev(e.(RShiftExpr).getLeftOperand(), ctx)
              .bitShiftRight(ev(e.(RShiftExpr).getRightOperand(), ctx))
        or
        result =
          ev(e.(BitwiseAndExpr).getLeftOperand(), ctx)
              .bitAnd(ev(e.(BitwiseAndExpr).getRightOperand(), ctx))
        or
        result =
          ev(e.(BitwiseOrExpr).getLeftOperand(), ctx)
              .bitOr(ev(e.(BitwiseOrExpr).getRightOperand(), ctx))
        or
        result = ev(e.(ComplementExpr).getOperand(), ctx).bitNot()
        or
        exists(int a, int b |
          a = ev(e.(BinaryOperation).getLeftOperand(), ctx) and
          b = ev(e.(BinaryOperation).getRightOperand(), ctx)
        |
          e instanceof GTExpr and (if a > b then result = 1 else result = 0)
          or
          e instanceof LTExpr and (if a < b then result = 1 else result = 0)
          or
          e instanceof GEExpr and (if a >= b then result = 1 else result = 0)
          or
          e instanceof LEExpr and (if a <= b then result = 1 else result = 0)
          or
          e instanceof EQExpr and (if a = b then result = 1 else result = 0)
          or
          e instanceof NEExpr and (if a != b then result = 1 else result = 0)
        )
        or
        exists(ConditionalExpr c, int k | c = e and k = ev(c.getCondition(), ctx) |
          k != 0 and result = ev(c.getThen(), ctx)
          or
          k = 0 and result = ev(c.getElse(), ctx)
        )
        or
        assumeCall(e.(FunctionCall).getTarget().getName(), result, _)
        or
        // a call to a function whose only return returns a constant (msgqGetMetaSize)
        exists(Function f, ReturnStmt r |
          f = e.(FunctionCall).getTarget() and
          not assumeCall(f.getName(), _, _) and
          r.getEnclosingFunction() = f and
          strictcount(ReturnStmt r2 | r2.getEnclosingFunction() = f) = 1 and
          result = ev(r.getExpr(), "top")
        )
        or
        result = paramValue(e.(VariableAccess).getTarget(), ctx)
        or
        not e.(VariableAccess).getTarget() instanceof Parameter and
        result = evalDef(reachingDef(e), ctx)
        or
        not exists(reachingDef(e)) and
        result = evalDef(onlyDef(e.(FieldAccess).getTarget()), "top")
      )
    )
  )
}

/** The value a live write stores. */
int evalDef(Element d, string ctx) {
  ctx = ctxName() and
  (
    result = ev(d.(AssignExpr).getRValue(), ctx)
    or
    result = ev(d.(Initializer).getExpr(), ctx)
    or
    exists(AssignArithmeticOperation a, int old, int r |
      a = d and old = ev(a.getLValue(), ctx) and r = ev(a.getRValue(), ctx)
    |
      a instanceof AssignAddExpr and result = old + r
      or
      a instanceof AssignSubExpr and result = old - r
      or
      a instanceof AssignMulExpr and result = old * r
      or
      a instanceof AssignDivExpr and r != 0 and result = old / r
    )
  )
}

/** `tx.rxHdrOff` for `pQueue->tx.rxHdrOff`: the field path below the base pointer. */
string fieldPath(VariableAccess a) {
  if a instanceof DotFieldAccess and a.(FieldAccess).getQualifier() instanceof VariableAccess
  then result = fieldPath(a.(FieldAccess).getQualifier()) + "." + a.getTarget().getName()
  else result = a.getTarget().getName()
}
