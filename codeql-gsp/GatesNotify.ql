/**
 * Gate export for the Notify flow (same Cfg as the corresponding path query).
 * Run with `codeql query run`; decoded by gen_gates.py. See GspGates.qll.
 */

import cpp
import GspTaint
import GspGates

module Cfg implements DataFlow::ConfigSig {
  predicate isSource(DataFlow::Node n) { notifyIndexSource(n) }

  predicate isSink(DataFlow::Node n) { notificationBufferSink(n) }

  predicate isBarrier(DataFlow::Node n) { returnDominatingBoundBarrier(n) }

  predicate isAdditionalFlowStep(DataFlow::Node a, DataFlow::Node b) {
    gspAdditionalFlowStep(a, b)
  }
}

import GateExport<Cfg>
