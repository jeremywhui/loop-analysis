/**
 * Layout export: the memory layout facts a harness needs to place GSP-controlled bytes,
 * taken from the extractor (so offsets and sizes are the compiled ones, not hand counts).
 * Run with `codeql query run`; decoded by gen_layout.py.
 *
 * Rows are (kind, name, member, value, extra, loc):
 *   struct  <struct>  ""        <sizeof>     ""                    <definition>
 *   field   <struct>  <field>   <offset>     "<size>|<type>|<nested struct or empty>"
 *   macro   <macro>   ""        <value>      ""                    <a use site>
 *   const   <func>    <const local>  <value>  ""                   <declaration>
 *   alloc   <func>    <lhs>     <size>       "<size argument variable>"  <call>
 *   ptr     <func>    <field>   <addend> | "align <gran>"  "<base field>"  <assignment>
 *   advance <func>    <local>   <step>       ""                    <p += step>
 *   eval    <func>[:<ctx>]  <lhs path>  <value>  ""               <assignment>
 *   carve   <func>    <field>   <offset>     "<base>"              <assignment>
 *   assume  <macro or function>  ""  <value>  "<what it means>"   <a use site>
 *
 * eval rows are every write the evaluator (Eval.qll) resolves in the functions that size
 * the shared buffer and lay out a queue: _getMsgQueueParams, GspMsgQueuesInit, and
 * msgqTxCreate once per queue (ctx cmd: its call in message_queue_cpu.c; ctx status:
 * the same call with the status queue's size, see assumeStatusQueue). carve rows are
 * the queue pointers GspMsgQueuesInit carves out of the buffer as base + offset.
 *
 * alloc and ptr rows cover the GSP message-queue setup in message_queue_cpu.c only:
 * the work area the status-queue receive loop copies into, and the pointers carved out
 * of it.
 */

import cpp
import LayoutNames
import Eval

/** A defined struct (not a union) and the name it is known by, typedef'd or tagged. */
predicate structName(Struct s, string name) {
  s.hasDefinition() and
  not s instanceof Union and
  (
    not s.isAnonymous() and name = s.getName()
    or
    exists(TypedefType t | t.getBaseType() = s and name = t.getName())
  )
}

/** Structs to export: the named roots and every struct nested by value inside one. */
predicate exported(Struct s) {
  exists(string n | structName(s, n) and layoutRoot(n))
  or
  exists(Struct p, Field f | exported(p) and f.getDeclaringType() = p and
    f.getUnspecifiedType() = s and structName(s, _))
}

Expr stripCasts(Expr e) {
  if e instanceof Cast then result = stripCasts(e.(Cast).getExpr()) else result = e
}

predicate queueSetup(Function f) {
  f.getFile().getBaseName() = "message_queue_cpu.c"
}

string locStr(Locatable l) {
  exists(Location loc | loc = l.getLocation() |
    result = loc.getFile().getRelativePath() + ":" + loc.getStartLine()
  )
}

predicate row(string kind, string name, string member, string value, string extra, string loc) {
  exists(Struct s | exported(s) and structName(s, name) |
    kind = "struct" and member = "" and value = s.getSize().toString() and extra = "" and
    loc = locStr(s)
    or
    exists(Field f, string nested |
      f.getDeclaringType() = s and
      kind = "field" and member = f.getName() and value = f.getByteOffset().toString() and
      (
        if structName(f.getUnspecifiedType(), _)
        then structName(f.getUnspecifiedType(), nested)
        else nested = ""
      ) and
      extra = f.getType().getSize().toString() + "|" + f.getType().toString() + "|" + nested and
      loc = locStr(f)
    )
  )
  or
  exists(MacroInvocation mi |
    mi.getMacroName()
        .regexpMatch("GSP_MSG_QUEUE_.*|MSGQ_.*|RPC_QUEUE_COUNT|RM_PAGE_(SIZE|SHIFT)") and
    kind = "macro" and name = mi.getMacroName() and member = "" and extra = "" and
    value = mi.getExpr().getValue() and
    loc = min(MacroInvocation m2 | m2.getMacroName() = name | locStr(m2))
  )
  or
  exists(Function f, LocalVariable v |
    queueSetup(f) and v.getFunction() = f and v.getType().isConst() and
    kind = "const" and name = f.getName() and member = v.getName() and extra = "" and
    value = v.getInitializer().getExpr().getValue() and
    loc = locStr(v)
  )
  or
  exists(Function f, FunctionCall c, Assignment a, FieldAccess lhs |
    queueSetup(f) and c.getEnclosingFunction() = f and
    c.getTarget().getName().matches("portMemAlloc%") and
    a.getRValue() = c and lhs = a.getLValue() and
    kind = "alloc" and name = f.getName() and member = lhs.getTarget().getName() and
    value = ev(c.getArgument(0), "top").toString() and
    extra = c.getArgument(0).toString() and
    loc = locStr(c)
  )
  or
  // p = base + k  (pMetaData = pCmdQueueElement + GSP_MSG_QUEUE_ELEMENT_SIZE_MAX)
  exists(Function f, Assignment a, FieldAccess lhs, AddExpr add, FieldAccess base, Expr k |
    queueSetup(f) and a.getEnclosingFunction() = f and
    lhs = a.getLValue() and add = stripCasts(a.getRValue()) and
    base = stripCasts(add.getAnOperand()) and k = add.getAnOperand() and stripCasts(k) != base and
    kind = "ptr" and name = f.getName() and member = lhs.getTarget().getName() and
    value = ev(k, "top").toString() and extra = base.getTarget().getName() and
    loc = locStr(a)
  )
  or
  // p = NV_ALIGN_UP(base, gran): the mask is not a constant (the macro spells it
  // ~((v) - (v) + (gran) - 1)), so export gran as written; gen_layout.py evaluates it.
  exists(Function f, Assignment a, FieldAccess lhs, MacroInvocation mi, FieldAccess base |
    queueSetup(f) and a.getEnclosingFunction() = f and
    lhs = a.getLValue() and mi.getMacroName() = "NV_ALIGN_UP" and
    mi.getExpr().getParent*() = a.getRValue() and
    base.getParent+() = mi.getExpr() and base.getTarget().getName().matches("p%") and
    kind = "ptr" and name = f.getName() and member = lhs.getTarget().getName() and
    value = "align " + mi.getUnexpandedArgument(1) and extra = base.getTarget().getName() and
    loc = locStr(a)
  )
  or
  // p += k on a local pointer (the receive loop's staging cursor, pTgt)
  exists(Function f, AssignPointerAddExpr a, LocalVariable v |
    queueSetup(f) and a.getEnclosingFunction() = f and
    a.getLValue() = v.getAnAccess() and v.getUnspecifiedType() instanceof PointerType and
    kind = "advance" and name = f.getName() and member = v.getName() and
    value = ev(a.getRValue(), "top").toString() and extra = "" and loc = locStr(a)
  )
}


/** Functions whose writes are exported as eval rows, and the context to evaluate them in. */
predicate evalFunction(Function f, string ctx) {
  f.getName() = ["_getMsgQueueParams", "GspMsgQueuesInit"] and inScope(f) and ctx = "top"
  or
  f.getName() = "msgqTxCreate" and inScope(f) and ctx = ["cmd", "status"]
}

predicate evalRow(string kind, string name, string member, string value, string extra, string loc) {
  exists(Function f, string ctx, Element d, Variable v |
    evalFunction(f, ctx) and liveDef(d, v, f) and
    kind = "eval" and
    (if ctx = "top" then name = f.getName() else name = f.getName() + ":" + ctx) and
    (
      member = fieldPath(d.(Assignment).getLValue())
      or
      d instanceof Initializer and member = v.getName()
    ) and
    value = evalDef(d, ctx).toString() and extra = "" and loc = locStr(d)
  )
  or
  // p = base + k inside a macro expansion (NvP64_PLUS_OFFSET), for the queue pointers
  exists(Function f, Assignment a, FieldAccess lhs, BinaryOperation add, VariableAccess base, Expr k |
    queueSetup(f) and a.getEnclosingFunction() = f and
    lhs = a.getLValue() and lhs.getTarget().getName().matches("p%Queue") and
    add.getParent*() = a.getRValue() and add.getOperator() = "+" and
    base = stripCasts(add.getAnOperand()) and base.getTarget().getName().matches("p%") and
    k = add.getAnOperand() and stripCasts(k) != base and
    kind = "carve" and name = f.getName() and member = lhs.getTarget().getName() and
    value = ev(k, "top").toString() and extra = base.getTarget().getName() and loc = locStr(a)
  )
  or
  exists(MacroInvocation mi, int v, string why |
    assumeMacro(mi.getMacroName(), v, why) and inScope(mi) and
    kind = "assume" and name = mi.getMacroName() and member = "" and value = v.toString() and
    extra = why and loc = min(MacroInvocation m2 | m2.getMacroName() = name and inScope(m2) | locStr(m2))
  )
  or
  exists(FunctionCall c, int v, string why |
    assumeCall(c.getTarget().getName(), v, why) and inScope(c) and
    kind = "assume" and name = c.getTarget().getName() and member = "" and value = v.toString() and
    extra = why and
    loc = min(FunctionCall c2 | c2.getTarget().getName() = name and inScope(c2) | locStr(c2))
  )
  or
  exists(FunctionCall c, string why | txCreateCall(c) and assumeStatusQueue(why) |
    kind = "assume" and name = "msgqTxCreate:status" and member = "" and value = "1" and
    extra = why and loc = locStr(c)
  )
}

from string kind, string name, string member, string value, string extra, string loc
where row(kind, name, member, value, extra, loc) or evalRow(kind, name, member, value, extra, loc)
select kind, name, member, value, extra, loc
