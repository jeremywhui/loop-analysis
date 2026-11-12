/**
 * Gate export for the Queue flow (same Cfg as the corresponding path query).
 * Run with `codeql query run`; decoded by gen_gates.py. See GspGates.qll.
 */

import cpp
import GspTaint
import GspGates

module Cfg implements DataFlow::ConfigSig {
  predicate isSource(DataFlow::Node n) { queueFieldSource(n) }

  predicate isSink(DataFlow::Node n) { uncheckedCopySink(n) }

  predicate isBarrier(DataFlow::Node n) { returnDominatingBoundBarrier(n) }

  predicate isAdditionalFlowStep(DataFlow::Node a, DataFlow::Node b) {
    gspAdditionalFlowStep(a, b)
  }
}

import GateExport<Cfg>
