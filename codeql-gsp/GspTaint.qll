/**
 * GspTaint — shared taint-flow model for the NVIDIA GSP malicious-GPU surface.
 *
 * One vetted flow model behind all three queries (queue fields, RPC payload
 * handlers, NV2080 notification buffer). Each query only chooses its sources and
 * sinks; the attacker-controlled source *types*, the sink shapes, the extra flow
 * steps, and the guard barrier all live here so they cannot drift apart.
 *
 * Flow-model decisions, each learned from a concrete false result:
 *   - addressOfStep / outParamStep: taint survives `&rpc_params->params` into a
 *     re-typed pointer, and `&localNotifyType` into an out-parameter helper
 *     (_gpuFilterSubDeviceEventInfo) — without these the NVLINK inband copy and
 *     the gpuNotifySubDeviceEvent index are missed.
 *   - returnDominatingBoundBarrier: a value is only barriered by an upper-bound
 *     comparison against a constant when that comparison DOMINATES the use, i.e.
 *     violating it forces a return. This (a) drops the execPartCount false
 *     positive (NV_ASSERT_OR_RETURN really returns) while (b) KEEPING the
 *     notifyIndex true positive (NV_ASSERT only logs — a no-op in release — so it
 *     does not control the sink). Matching the re-read by same declaration in the
 *     same function also protects sinks that re-read a guarded field/parameter.
 */

import cpp
import semmle.code.cpp.dataflow.new.TaintTracking
import semmle.code.cpp.controlflow.Guards

/* ------------------------------------------------------------------ sources */

/** A struct read out of attacker-controlled GSP DMA memory. */
class SharedRegionType extends Struct {
  SharedRegionType() {
    this.getName()
        .regexpMatch("GSP_MSG_QUEUE_ELEMENT|msgqMetadata|msgqTxHeader|msgqRxHeader")
  }
}

/** The RPC message header and its per-function + embedded NV2080 payload structs. */
class RpcPayloadType extends Struct {
  RpcPayloadType() {
    this.getName()
        .regexpMatch("rpc_message_header_v.*|rpc_[A-Za-z0-9_]*_v[0-9][0-9_]*|" +
          "NV2080_CTRL_[A-Za-z0-9_]*PARAMS_v[0-9][0-9_]*")
  }
}

/** A read (not a write target) of a field of `t`. */
private predicate fieldReadOf(FieldAccess fa, Struct t) {
  fa.getTarget().getDeclaringType() = t and
  not exists(Assignment a | a.getLValue() = fa)
}

/** Source: a field of the status/command queue region. */
predicate queueFieldSource(DataFlow::Node node) {
  fieldReadOf(node.asExpr(), any(SharedRegionType t))
}

/** Source: an RPC payload field, or the raw payload pointer handlers cast through. */
predicate rpcPayloadSource(DataFlow::Node node) {
  fieldReadOf(node.asExpr(), any(RpcPayloadType t))
  or
  exists(FieldAccess fa | fa = node.asExpr() |
    fa.getTarget().getName() = ["message_buffer", "rpc_message_data"] and
    not exists(Assignment a | a.getLValue() = fa)
  )
}

/** Source: the attacker-controlled notify selector carried by POST_EVENT. */
predicate notifyIndexSource(DataFlow::Node node) {
  exists(FieldAccess fa | fa = node.asExpr() |
    fa.getTarget().getName().regexpMatch("notifyIndex|event") and
    fa.getTarget().getDeclaringType().getName()
        .regexpMatch("rpc_.*_v[0-9].*|NV2080_CTRL_.*PARAMS.*") and
    not exists(Assignment a | a.getLValue() = fa)
  )
}

/* -------------------------------------------------------------------- sinks */

/** Length-style argument of a copy/set/checksum primitive. */
private predicate copyLenArg(FunctionCall fc, Expr lenArg) {
  exists(string n | n = fc.getTarget().getName() |
    n.regexpMatch("(?i)(memcpy|memmove|__builtin_memcpy|__builtin_memmove|os_mem_copy)") and
    lenArg = fc.getArgument(2)
    or
    n.regexpMatch("(?i)(memset|__builtin_memset|os_mem_set)") and lenArg = fc.getArgument(2)
    or
    n = "portMemCopy" and lenArg = fc.getArgument([1, 3])
    or
    n = "portMemSet" and lenArg = fc.getArgument(2)
    or
    n = "_checkSum32" and lenArg = fc.getArgument(1)
  )
}

/** A loop whose body performs a byte copy (the staging-loop shape). */
private predicate loopWithCopyBody(Loop loop, RelationalOperation cond) {
  cond = loop.getCondition().getAChild*() and
  exists(FunctionCall copy |
    copy.getEnclosingStmt() = loop.getStmt().getAChild*() and
    copy.getTarget().getName().regexpMatch("(?i)(memcpy|memmove|portMemCopy|os_mem_copy)")
  )
}

/** Sink: an array index, a copy/set length, or the bound of a copy loop. */
predicate uncheckedCopySink(DataFlow::Node sink) {
  exists(ArrayExpr ae | ae.getArrayOffset() = sink.asExpr())
  or
  exists(FunctionCall fc, Expr lenArg | copyLenArg(fc, lenArg) | lenArg = sink.asExpr())
  or
  exists(Loop loop, RelationalOperation cond |
    loopWithCopyBody(loop, cond) and sink.asExpr() = cond.getAnOperand()
  )
}

/** Sink: an index of notifyActions[], or a slot arg of the notification writers. */
predicate notificationBufferSink(DataFlow::Node sink) {
  exists(ArrayExpr ae |
    ae.getArrayBase().(FieldAccess).getTarget().getName() = "notifyActions" and
    ae.getArrayOffset() = sink.asExpr()
  )
  or
  exists(FunctionCall fc |
    fc.getTarget().getName().regexpMatch("notifyFillNotifierMemory|osEventNotification.*") and
    sink.asExpr() = fc.getAnArgument()
  )
}

/* --------------------------------------------------------- extra flow steps */

/** Taint through `&tainted_aggregate` (handles `NV2080_CTRL_.. *d = &rpc_params->params`). */
private predicate addressOfStep(DataFlow::Node n1, DataFlow::Node n2) {
  exists(AddressOfExpr ao | ao.getOperand() = n1.asExpr() and n2.asExpr() = ao)
}

/**
 * Out-parameter passthrough: `v = tainted;` then `&v` escapes to a callee — restore
 * the taint the SSA clobber drops, so later rvalue reads of `v` stay tainted
 * (models `localNotifyType = notifyIndex;` surviving the `&localNotifyType` call).
 */
private predicate outParamStep(DataFlow::Node n1, DataFlow::Node n2) {
  exists(Variable v, AssignExpr ae, VariableAccess use |
    ae.getLValue().(VariableAccess).getTarget() = v and
    n1.asExpr() = ae.getRValue() and
    use.getTarget() = v and
    use.isRValue() and
    use = n2.asExpr() and
    // Only for the out-parameter clobber case: v's address escapes to a callee
    // (e.g. `&localNotifyType` passed to _gpuFilterSubDeviceEventInfo). Applying
    // this to every local reassignment causes a path explosion and over-taint.
    exists(FunctionCall fc, AddressOfExpr ao |
      ao.getOperand().(VariableAccess).getTarget() = v and fc.getAnArgument() = ao
    )
  )
}

/** The combined extra flow steps every GSP query uses. */
predicate gspAdditionalFlowStep(DataFlow::Node n1, DataFlow::Node n2) {
  addressOfStep(n1, n2) or outParamStep(n1, n2)
}

/* ------------------------------------------------------------------ barrier */

/**
 * `node` reads a declaration (field or variable) that is compared against a
 * constant upper bound by a guard which DOMINATES this read — i.e. a check whose
 * failure returns. This is the semantic distinction between NV_ASSERT_OR_RETURN
 * (controls the use → barrier) and bare NV_ASSERT (logs only, does not control →
 * not a barrier), and it matches a guarded value even when the sink re-reads it.
 */
predicate returnDominatingBoundBarrier(DataFlow::Node node) {
  exists(Access sinkAcc, GuardCondition g, Access checkAcc, Expr bound, int k |
    sinkAcc = node.asExpr() and
    checkAcc.getTarget() = sinkAcc.getTarget() and
    checkAcc.getEnclosingFunction() = sinkAcc.getEnclosingFunction() and
    bound.isConstant() and
    // `ensuresLt` sees through `!`, `NV_UNLIKELY`/`__builtin_expect`, `&&`/`||`:
    // the sink's basic block is entered only when checkAcc < bound (+k), i.e. a
    // check whose failure returns (NV_ASSERT_OR_RETURN, `if (x >= C) return`).
    // Bare NV_ASSERT does NOT ensure this (it only logs), so it is not a barrier.
    g.ensuresLt(checkAcc, bound, k, sinkAcc.getBasicBlock(), true)
  )
}
