/**
 * @name Attacker-controlled GSP queue field reaching an unchecked index/bound/length
 * @description A field read from the GSP shared status/command queue region
 *              (GSP_MSG_QUEUE_ELEMENT / msgqMetadata / msgqTx|RxHeader) that flows
 *              into an array index, a copy-loop bound, or a memcpy/portMemCopy
 *              length without a return-dominating upper-bound check. Under the
 *              malicious-GPU threat model every such field is attacker-controlled.
 *              Known positive: message_queue_cpu.c:617 (the nElements staging copy).
 * @kind path-problem
 * @problem.severity error
 * @id gsp/tainted-queue-field-to-unchecked-sink
 * @tags security external/cwe/cwe-129 external/cwe/cwe-787
 */

import cpp
import GspTaint

module Cfg implements DataFlow::ConfigSig {
  predicate isSource(DataFlow::Node n) { queueFieldSource(n) }

  predicate isSink(DataFlow::Node n) { uncheckedCopySink(n) }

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
  "Attacker-controlled GSP queue field '" +
    source.getNode().asExpr().(FieldAccess).getTarget().getName() +
    "' reaches an unchecked index/bound/length sink."
