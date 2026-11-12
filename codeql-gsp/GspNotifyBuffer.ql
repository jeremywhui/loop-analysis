/**
 * @name Attacker-controlled GSP notifyIndex reaching the NV2080 notification buffer / notifyActions[]
 * @description The GSP POST_EVENT RPC carries an attacker-controlled notifyIndex
 *              (malicious-GPU model). In gpuNotifySubDeviceEvent_IMPL it is only
 *              "checked" by NV_ASSERT(notifyIndex < NV2080_NOTIFIERS_MAXCOUNT), a
 *              no-op in release builds (it logs but does not return, so it does NOT
 *              dominate the use), then used to index pSubdevice->notifyActions[190]
 *              and as the slot for notifyFillNotifierMemory, which writes the client
 *              NV2080 notification buffer. This is the gpuNotifySubDeviceEvent OOB the
 *              fuzzing loop hit (KASAN). The shared barrier keeps this true positive
 *              because NV_ASSERT does not control the sink.
 * @kind path-problem
 * @problem.severity error
 * @id gsp/notifyindex-to-notification-buffer
 * @tags security external/cwe/cwe-129 external/cwe/cwe-787
 */

import cpp
import GspTaint

module Cfg implements DataFlow::ConfigSig {
  predicate isSource(DataFlow::Node n) { notifyIndexSource(n) }

  predicate isSink(DataFlow::Node n) { notificationBufferSink(n) }

  predicate isBarrier(DataFlow::Node n) { returnDominatingBoundBarrier(n) }

  predicate isAdditionalFlowStep(DataFlow::Node a, DataFlow::Node b) {
    gspAdditionalFlowStep(a, b)
  }
}

module Flow = TaintTracking::Global<Cfg>;

import Flow::PathGraph

from Flow::PathNode source, Flow::PathNode sink
where Flow::flowPath(source, sink)
select sink.getNode(), source, sink,
  "Attacker-controlled notifyIndex '" +
    source.getNode().asExpr().(FieldAccess).getTarget().getName() +
    "' reaches an unguarded notification-buffer index/slot (NV_ASSERT is a no-op)."
