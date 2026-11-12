/**
 * @name Attacker-controlled GSP RPC payload field reaching an unchecked index/bound/length
 * @description The GSP RPC payload (rpc_message_header.rpc_message_data[], i.e. the
 *              per-function rpc_<name>_v<ver> structs and their embedded
 *              NV2080_CTRL_*_PARAMS sub-structs that every _kgspRpc* handler reads
 *              via RPC_PARAMS) is attacker-controlled under the malicious-GPU model.
 *              Each handler re-derives its payload from pRpc->message_buffer, so the
 *              taint originates intraprocedurally (no need to trace the indirect
 *              `switch (function)` dispatch) and then flows -- often interprocedurally
 *              as a call argument -- into an array index, copy-loop bound, or copy
 *              length. Known positives: message_queue_cpu.c:617 (elemCount),
 *              kernel_nvlink.c:807 (NVLINK inband dataSize copy).
 * @kind path-problem
 * @problem.severity error
 * @id gsp/tainted-rpc-payload-to-unchecked-sink
 * @tags security external/cwe/cwe-129 external/cwe/cwe-787 external/cwe/cwe-125
 */

import cpp
import GspTaint

module Cfg implements DataFlow::ConfigSig {
  predicate isSource(DataFlow::Node n) { rpcPayloadSource(n) }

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
  "Attacker-controlled RPC payload field '" +
    source.getNode().asExpr().(FieldAccess).getTarget().getName() +
    "' reaches an unchecked index/bound/length sink."
