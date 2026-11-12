#!/usr/bin/env python3
"""
gen_gates.py — turn the CodeQL gate export (codeql-gsp/GspGates.qll) into Z3.

For every finding (source -> sink path) of the Queue / Notify / Rpc flows:

  1. REACH     gates ∧ defs ∧ links                 SAT?  (else: path infeasible)
  2. VIOLATE   ... ∧ sink_value >u max_ok            SAT?  (only if a bound is known)
  3. RANGE     max sink_value under the gates         (when no bound is known)

and writes one runnable SMT-LIB2 file per finding (gates/<flow>/<n>.smt2, run with
`z3 file.smt2`) plus gates/summary.md and gates/summary.json.

For every VIOLATION / UNBOUNDED-SINK finding it also solves for seed witnesses (the
smallest sink value past the bound, and the largest) and writes gates/seeds.json: the
C struct fields to set and the GSP event number that routes to the source. The fuzzing
loop (~/loop) turns those into syzkaller programs with StepStone-fuzzer's
tools/syz-gateseed every round.

Modelling (see GspGates.qll for the S-expression grammar):
  * Locals are SSA symbols. A symbol whose SSA definition lies inside a loop gets one
    copy per path node ("instant"), so `i < n` true inside the loop and false after
    it do not contradict each other. Loop back-edges are cut (over-approximation).
  * Fields (F:...) and globals (G:...) are ONE symbol shared by every instant. This
    is right for the staging copy and attacker-chosen RPC payload; it is optimistic
    for kernel state written between two reads (a GUARDED verdict that relies on such
    a field is listed with its core so you can check it).
  * Calls: `_checkSum32` is modelled as a free 32-bit value — justified by the proof
    in checksum_z3.py that the attacker can always make it 0. `msgqRxGetReadBuffer(h, n)`
    is non-NULL iff n < rxAvail, rxAvail <= RX_MSG_COUNT-1 = 62 and attacker-chosen per
    call (Q:rxAvail@... symbols); a loop counter passed as n is bounded by the previous
    pass's rxAvail, and a loop-bound sink must reach its overflowing pass. Seed specs
    report the needed rxAvail as requires.rx_avail_min. Every other call, every
    `opaque` term and every out-parameter write ("havoc") is a fresh free variable and
    is reported, so a SAT result shows what it assumed.
  * Sound direction: UNSAT (INFEASIBLE / GUARDED) holds for every behaviour of the free
    terms; SAT (VIOLATION) is a candidate whose witness may rely on the listed
    assumptions.

Usage: .venv/bin/python gen_gates.py [--flows Queue,Notify,Rpc] [--timeout-ms 20000]
"""

import argparse
import json
import re
import sys
from collections import defaultdict
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parent
SRC = Path("/home/jeremy/nvidia_bug_finding/linux/open-gpu-kernel-modules")
OUT = ROOT / "gates"
EXPORT = ROOT / "gates-out"

# Assumption literal: unmodelled callees leave their out-parameters unchanged.
PASSTHRU = z3.Bool("assume_outparams_passthrough")

# Calls with a justified model. Value = note shown in the report.
MODELS = {
    "_checkSum32": "attacker-satisfiable: checksum_z3.py proves checkSum := H^L passes",
    "msgqRxGetReadBuffer": "modelled: non-NULL iff n < rxAvail, rxAvail <= RX_MSG_COUNT-1 (see RX_MSG_COUNT)",
}

# Status (rx) queue element count. msgqRxLink (msgq.c:315) copies rx.msgCount from the
# GSP's header but rejects it unless it equals (statusQueueSize - entryOff) / msgSize
# (msgq.c:379-384), with statusQueueSize 0x40000 by default (message_queue_cpu.c:72,
# larger only via a registry key), msgSize GSP_MSG_QUEUE_ELEMENT_SIZE_MIN = 0x1000 and
# entryOff >= one page -> 63. The harness reads the same value back (LEDGER: "rx.msgCount
# 0x3f"). msgqRxGetReadAvailable (msgq.c:600) reduces writePtr + msgCount - readPtr
# modulo msgCount once, so rxAvail <= msgCount - 1 = 62 whatever writePtr the GSP
# publishes, and msgqRxGetReadBuffer(h, n) (msgq.c:627) is NULL exactly when n >= rxAvail
# (the cached rxAvail and the re-read one are both bounded the same way). The GSP picks
# writePtr, so within that bound rxAvail is attacker-chosen, freshly at every call.
RX_MSG_COUNT = 63

# Loop counters passed as n to msgqRxGetReadBuffer: SSA phi key -> the call's location.
# Filled by load_flow. The extractor exports the counter's `i++` as opaque and loop
# back-edges are cut, so without help `i` is unbounded; see Finding.model_rx_counter.
RX_COUNTERS = {}


def find_rx_counters(defs):
    def walk(n):
        if not isinstance(n, list):
            return
        if n[0] == "call" and n[3] == "msgqRxGetReadBuffer" and len(n) == 7:
            a = n[6]
            while isinstance(a, list) and a[0] == "cast":
                a = a[3]
            if isinstance(a, list) and a[0] == "sym" and any(k == "phi" for k, _ in defs.get(a[3], {}).get("rows", [])):
                RX_COUNTERS[a[3]] = n[4]
        for c in n[1:]:
            walk(c)
    for d in defs.values():
        for kind, val in d["rows"]:
            if kind == "def" and "msgqRxGetReadBuffer" in val:
                walk(parse(val))

# --------------------------------------------------------------- S-expressions
_TOK = re.compile(r'\(|\)|"[^"]*"|[^\s()]+')


def parse(s):
    toks = _TOK.findall(s)
    pos = 0

    def rd():
        nonlocal pos
        t = toks[pos]
        pos += 1
        if t == "(":
            out = []
            while toks[pos] != ")":
                out.append(rd())
            pos += 1
            return out
        return t[1:-1] if t.startswith('"') else t

    return rd()


def resize(x, w, signed):
    cw = x.size()
    if cw == w:
        return x
    if cw < w:
        return z3.SignExt(w - cw, x) if signed else z3.ZeroExt(w - cw, x)
    return z3.Extract(w - 1, 0, x)


def truth(x):
    return x != 0


def b2bv(c, w):
    return z3.If(c, z3.BitVecVal(1, w), z3.BitVecVal(0, w))


def short(s, n=90):
    s = " ".join(s.split())
    return s if len(s) <= n else s[: n - 3] + "..."


_src_cache = {}


def src_line(loc):
    """'path:line:col' -> source text of that line."""
    try:
        path, line, _ = loc.rsplit(":", 2)
        if path not in _src_cache:
            _src_cache[path] = (SRC / path).read_text(errors="replace").splitlines()
        return _src_cache[path][int(line) - 1].strip()
    except Exception:
        return "?"


# ------------------------------------------------------------------ the model
class Finding:
    def __init__(self, flow, row, defs):
        (self.fid, self.sink_loc, self.src_loc, self.src_field, self.kind, value, bound) = row
        self.flow = flow
        self.value_sx = parse(value)
        self.bound = int(bound) if bound else None
        self.bound_note = "array length / dest size from the type" if bound else None
        self.defs = defs
        self.guards = []  # (instant, guardLoc, pol, sexpr)
        self.links = []   # (useLoc, paramUse, argLoc, arg)
        self.routes = []  # (eventValue, eventName, handler): GSP events that reach the source
        # assumptions encountered while building terms
        self.free_calls = {}   # name@loc -> note
        self.havocs = {}       # sym -> reason
        self.opaques = set()
        self._defs_done = set()
        self.def_constraints = []
        self.model_cons = []   # (bool, label, loc): constraints from modelled calls
        # split_all: give EVERY local (except parameters) its own copy per path node.
        # Used when the path re-enters a function (two invocations must be allowed to
        # take different branches); coarser but still sound.
        self.split_all = False

    def clone(self, split_all):
        g = Finding.__new__(Finding)
        g.__init__(self.flow, (self.fid, self.sink_loc, self.src_loc, self.src_field, self.kind,
                               "(const 1 u 0)", str(self.bound) if self.bound is not None else ""), self.defs)
        g.value_sx, g.guards, g.links, g.split_all = self.value_sx, self.guards, self.links, split_all
        g.bound, g.bound_note, g.routes = self.bound, self.bound_note, self.routes
        return g

    def is_variant(self, d):
        if d is None:
            return False
        if d["variant"]:
            return True
        return self.split_all and not any(k == "param" for k, _ in d["rows"])

    # -- symbol naming
    def symname(self, key, w, instant):
        d = self.defs.get(key)
        if self.is_variant(d) and instant is not None:
            return f"{key}@@{instant}~{w}", key, instant
        return f"{key}~{w}", key, (instant if self.is_variant(d) else None)

    def term(self, n, inst):
        """S-expr -> (z3 bitvector, signed?)."""
        tag = n[0]
        if tag == "bin":
            op, w, s, a, b = n[1], int(n[2]), n[3], n[4], n[5]
            x, xs = self.term(a, inst)
            y, ys = self.term(b, inst)
            w = w or 64
            if op in ("&&", "||"):
                f = z3.And if op == "&&" else z3.Or
                return b2bv(f(truth(x), truth(y)), w), s == "s"
            if op == ",":
                return resize(y, w, ys), s == "s"
            if op in ("<<", ">>"):
                y = resize(y, x.size(), False)
                r = (x << y) if op == "<<" else ((x >> y) if xs else z3.LShR(x, y))
                return resize(r, w, xs), s == "s"
            cw = max(x.size(), y.size())
            x, y = resize(x, cw, xs), resize(y, cw, ys)
            sg = xs  # usual arithmetic conversions already applied by the extractor
            cmp = {
                "==": lambda: x == y, "!=": lambda: x != y,
                "<": lambda: (x < y) if sg else z3.ULT(x, y),
                "<=": lambda: (x <= y) if sg else z3.ULE(x, y),
                ">": lambda: (x > y) if sg else z3.UGT(x, y),
                ">=": lambda: (x >= y) if sg else z3.UGE(x, y),
            }
            if op in cmp:
                return b2bv(cmp[op](), w), s == "s"
            arith = {
                "+": lambda: x + y, "-": lambda: x - y, "*": lambda: x * y,
                "&": lambda: x & y, "|": lambda: x | y, "^": lambda: x ^ y,
                "/": lambda: (x / y) if sg else z3.UDiv(x, y),
                "%": lambda: z3.SRem(x, y) if sg else z3.URem(x, y),
            }
            if op in arith:
                return resize(arith[op](), w, sg), s == "s"
            return self.fresh(f"op{op}", w, inst), s == "s"
        if tag == "un":
            op, w, s, a = n[1], int(n[2]) or 64, n[3], n[4]
            x, xs = self.term(a, inst)
            if op == "!":
                return b2bv(x == 0, w), s == "s"
            x = resize(x, w, xs)
            return {"-": -x, "~": ~x, "+": x}[op], s == "s"
        if tag == "cond":
            w, s = int(n[1]) or 64, n[2]
            c, _ = self.term(n[3], inst)
            a, as_ = self.term(n[4], inst)
            b, bs = self.term(n[5], inst)
            return z3.If(truth(c), resize(a, w, as_), resize(b, w, bs)), s == "s"
        w, s = int(n[1]) or 64, n[2]
        if tag == "const":
            return z3.BitVecVal(int(n[3]) % (1 << w), w), s == "s"
        if tag == "cast":
            x, xs = self.term(n[3], inst)
            if s == "b":
                return b2bv(truth(x), w), False
            return resize(x, w, xs), s == "s"
        if tag == "sym":
            name, key, kinst = self.symname(n[3], w, inst)
            v = z3.BitVec(name, w)
            self.add_defs(key, kinst, v)
            return v, s == "s"
        if tag == "call":
            fname, loc = n[3], n[4]
            args = [self.term(a, inst) for a in n[5:]]  # also records their defs/assumptions
            self.free_calls[f"{fname}@{loc}"] = MODELS.get(fname, "unmodelled call: free return value")
            ret = z3.BitVec(f"call:{fname}@{loc}@@{inst}~{w}", w)
            if fname == "msgqRxGetReadBuffer" and len(args) == 2:
                self.model_rx_read_buffer(ret, args[1], loc, inst)
            return ret, s == "s"
        if tag == "opaque":
            self.opaques.add(n[3])
            return z3.BitVec(f"opaque:{n[3]}@@{inst}~{w}", w), s == "s"
        raise ValueError(f"unknown node {tag}")

    def model_rx_read_buffer(self, ret, n, loc, inst):
        """msgqRxGetReadBuffer(h, n): ret != NULL  <=>  n < rxAvail <= RX_MSG_COUNT-1.

        rxAvail gets its own symbol per call instant (the GSP may move writePtr
        between calls), named Q:... so seed witnesses report how many elements the
        status queue must hold. The constraints are gates (tracked, so they appear in
        unsat cores and as named asserts in the .smt2)."""
        nv, ns = n
        avail = self.rx_avail(loc, inst)
        short_loc = loc.rsplit("/", 1)[-1]
        self.model_cons.append(((ret != 0) == z3.ULT(resize(nv, 32, ns), avail),
                                f"model msgqRxGetReadBuffer@{short_loc} != NULL iff n < rxAvail", loc))

    def rx_avail(self, read_loc, tag):
        a = z3.BitVec(f"Q:rxAvail@{read_loc}@@{tag}~32", 32)
        self.model_cons.append((z3.ULE(a, RX_MSG_COUNT - 1),
                                f"model rxAvail <= {RX_MSG_COUNT - 1} (msgCount {RX_MSG_COUNT})", read_loc))
        return a

    def model_rx_counter(self, key, v, kinst):
        """Invariant of `for (i = 0; i < N; i++) { p = msgqRxGetReadBuffer(h, i); if (!p) break/return; ... }`:
        i is 0, or i-1 was read successfully, i.e. i-1 < rxAvail of that pass, so
        i <= rxAvail <= RX_MSG_COUNT-1 at every point. (The extractor gives `i++` as
        opaque, so this is the only thing bounding i.)"""
        read_loc = RX_COUNTERS[key]
        a = self.rx_avail(read_loc, f"prev:{kinst}")
        self.model_cons.append((z3.ULE(resize(v, 32, False), a),
                                f"model {key.split('::')[-1].split('#')[0]} <= rxAvail of the previous pass "
                                f"(each pass read element i before i++)", read_loc))

    def model_rx_progress(self):
        """A loop-bound sink `i < N` overflows on the pass i = min(N, bound) - 1, so that
        pass must run: its read of element i must succeed. Applied to loopbound sinks
        whose loop counter (same source line) is an RX counter."""
        if self.kind != "loopbound":
            return
        line = self.sink_loc.rsplit(":", 1)[0]
        for key, read_loc in RX_COUNTERS.items():
            if not key.rsplit("@", 1)[-1].split(":")[0] == line.rsplit(":", 1)[-1]:
                continue
            if not self.sink_loc.startswith(read_loc.rsplit(":", 2)[0] + ":"):
                continue
            i, _ = self.term(["sym", "32", "u", key], self.sink_loc)
            n = resize(self.value, 32, False)
            last = z3.If(z3.ULT(n, self.bound), n, z3.BitVecVal(self.bound, 32)) if self.bound else n
            a = self.rx_avail(read_loc, f"progress:{self.sink_loc}")
            self.model_cons.append((z3.Implies(n != 0, z3.And(i == last - 1, z3.ULT(i, a))),
                                    "model loop progress: the overflowing pass i = min(N, bound)-1 reads element i",
                                    read_loc))

    def fresh(self, what, w, inst):
        self.opaques.add(what)
        return z3.BitVec(f"fresh:{what}@@{inst}~{w}", w)

    def add_defs(self, key, kinst, v):
        """Constrain SSA symbol `key` (at instant kinst) by its definitions."""
        if (key, kinst, v.size()) in self._defs_done:
            return
        self._defs_done.add((key, kinst, v.size()))
        d = self.defs.get(key)
        if d is None:
            return  # field / global read: free, shared
        rhs_inst = kinst if self.is_variant(d) else f"def:{key}"
        rows = d["rows"]
        if key in RX_COUNTERS:
            self.model_rx_counter(key, v, kinst)
        if any(k == "phi" for k, _ in rows):
            # phi: v is one of its ULTIMATE non-phi definitions. Resolving through
            # phi chains (instead of phi = phi-input) cuts loop back-edge cycles that
            # would otherwise leave v unconstrained.
            alts = []
            for u in self.ultimate(key):
                t, ts = self.term(["sym", str(v.size()), "u", u], kinst)
                alts.append(v == t)
            if alts:
                self.def_constraints.append((z3.Or(alts) if len(alts) > 1 else alts[0], f"phi {key}"))
            return
        for kind, val in rows:
            if kind == "def":
                t, ts = self.term(parse(val), rhs_inst)
                self.def_constraints.append((v == resize(t, v.size(), ts), f"def {key}"))
            elif kind == "havoc":
                self.havocs[key] = val
            elif kind == "outparam":
                # optional assumption: the callee left *p unchanged
                t, ts = self.term(parse(val), rhs_inst)
                self.def_constraints.append(
                    (z3.Implies(PASSTHRU, v == resize(t, v.size(), ts)), f"out-param passthrough {key}"))
            # "param": free, linked by gate_links when on the path

    def ultimate(self, key, seen=None):
        seen = set() if seen is None else seen
        if key in seen:
            return []
        seen.add(key)
        d = self.defs.get(key)
        if d is None or not any(k == "phi" for k, _ in d["rows"]):
            return [key]
        out = []
        for kind, val in d["rows"]:
            if kind == "phi":
                for u in self.ultimate(parse(val)[3], seen):
                    if u not in out:
                        out.append(u)
        return out

    # -- build all constraints
    def build(self):
        cons = []  # (bool, label, loc)
        seen = set()
        for inst, gloc, pol, sx in self.guards:
            k = (inst, gloc, pol, sx)
            if k in seen:
                continue
            seen.add(k)
            n = parse(sx)
            if n[0] == "const":   # do { } while (0) macro loops
                continue
            t, _ = self.term(n, inst)
            cons.append((truth(t) == z3.BoolVal(pol), f"{'' if pol else '!'}({short(src_line(gloc), 60)})", gloc))
        for use_loc, use, arg_loc, arg in self.links:
            u, us = self.term(parse(use), use_loc)
            a, as_ = self.term(parse(arg), arg_loc)
            cons.append((u == resize(a, u.size(), as_), "arg->param", arg_loc))
        val, vs = self.term(self.value_sx, self.sink_loc)
        self.value = resize(val, 64, vs)
        self.value_signed = vs
        self.model_rx_progress()
        # last: terms built above (including lazily added SSA defs) fill model_cons
        cons.extend(dict.fromkeys(self.model_cons))
        return cons


def load_flow(flow):
    d = json.loads((EXPORT / f"{flow}.json").read_text())
    defs = {}
    for sym, variant, kind, val in d["gate_defs"]["tuples"]:
        e = defs.setdefault(sym, {"variant": False, "rows": []})
        e["variant"] |= bool(variant)
        e["rows"].append((kind, val))
    find_rx_counters(defs)
    findings = {}
    for row in d["gate_findings"]["tuples"]:
        findings[row[0]] = Finding(flow, row, defs)
    for fid, inst, gloc, pol, sx in d["gate_guards"]["tuples"]:
        if fid in findings:
            findings[fid].guards.append((inst, gloc, pol, sx))
    for fid, use_loc, use, arg_loc, arg in d["gate_links"]["tuples"]:
        if fid in findings:
            findings[fid].links.append((use_loc, use, arg_loc, arg))
    for fid, val, name, handler in d.get("gate_routes", {}).get("tuples", []):
        if fid in findings and (int(val), name, handler) not in findings[fid].routes:
            findings[fid].routes.append((int(val), name, handler))
    for key, ctype, field, off, bits in d.get("gate_fields", {}).get("tuples", []):
        FIELDS[key] = {"ctype": ctype, "field": field, "offset": off, "bits": bits}
    for ctype, field, off in d.get("gate_struct_fields", {}).get("tuples", []):
        STRUCTS.setdefault(ctype, {})[field] = off
    return list(findings.values())


# Field metadata from every flow's export: "F:fn:path" -> C struct/field, and C struct -> members.
FIELDS = {}
STRUCTS = {}


def load_bounds():
    p = ROOT / "gate_bounds.json"
    return json.loads(p.read_text()) if p.exists() else {}


# ------------------------------------------------------------------ solving
def solve(f, timeout_ms, bounds):
    if f.sink_loc in bounds:   # before build(): model_rx_progress uses the bound
        b = bounds[f.sink_loc]
        f.bound, f.bound_note = b["max_ok"] + 1, b["why"]
    cons = f.build()
    res = {
        "flow": f.flow, "sink": f.sink_loc, "source": f.src_loc, "field": f.src_field,
        "kind": f.kind, "sink_src": src_line(f.sink_loc), "n_gates": len(cons),
        "bound": f.bound, "bound_note": f.bound_note,
    }
    tracked = []
    s = z3.Solver()
    s.set(timeout=timeout_ms, unsat_core=True)
    for c, why in f.def_constraints:
        s.add(c)
    for i, (c, label, loc) in enumerate(cons):
        p = z3.Bool(f"g{i}")
        tracked.append((p, label, loc))
        s.assert_and_track(c, p)

    r = s.check()
    if r == z3.unsat:
        res["verdict"] = "INFEASIBLE"
        res["core"] = core_info(s, tracked)
    elif r == z3.unknown:
        res["verdict"] = "UNKNOWN(reach)"
    elif f.bound is not None:
        viol = z3.UGE(f.value, z3.BitVecVal(f.bound, 64))
        pv = z3.Bool("violation")
        s.assert_and_track(viol, pv)
        r_strict = s.check(PASSTHRU) if f.havocs else None
        if r_strict == z3.sat:
            res["verdict"] = "VIOLATION"
            res["witness"] = witness(s.model(), f)
        else:
            r2 = s.check()
            if r2 == z3.sat:
                # only reachable if some unmodelled callee rewrites an out-parameter
                res["verdict"] = "VIOLATION" if not f.havocs else "VIOLATION?outparam"
                res["witness"] = witness(s.model(), f)
            elif r2 == z3.unsat:
                res["verdict"] = "GUARDED"
                res["core"] = core_info(s, tracked)
            else:
                res["verdict"] = "UNKNOWN(violation)"
    else:
        res["verdict"] = "UNBOUNDED-SINK"
        o = z3.Optimize()
        o.set(timeout=timeout_ms)
        for c, _ in f.def_constraints:
            o.add(c)
        for c, _, _ in cons:
            o.add(c)
        if f.havocs and s.check(PASSTHRU) == z3.sat:
            o.add(PASSTHRU)
            res["max_under"] = "out-params pass through"
        h = o.maximize(f.value)
        if o.check() == z3.sat:
            mv = o.model().eval(f.value, model_completion=True)
            res["max_value"] = mv.as_long()
            res["max_exact"] = z3.is_bv_value(h.value())
            res["witness"] = witness(o.model(), f)
    if res["verdict"] in ("VIOLATION", "VIOLATION?outparam", "UNBOUNDED-SINK"):
        strict = bool(f.havocs) and (res["verdict"] == "VIOLATION" or "max_under" in res)
        floor = f.bound if f.bound is not None else SEED_FLOOR_UNBOUNDED
        res["seed_witnesses"] = seed_witnesses(f, cons, floor, timeout_ms, strict)
    res["routes"] = f.routes
    res["assumes_calls"] = sorted(f.free_calls.items())
    res["havoc"] = sorted(f.havocs.items())
    res["n_opaque"] = len(f.opaques)
    res["sink_depends_on"] = sink_cone(f)
    return res, cons


# Smallest sink value an UNBOUNDED-SINK seed aims for: one page, past most small buffers.
SEED_FLOOR_UNBOUNDED = 0x1000


def seed_witnesses(f, cons, floor, timeout_ms, strict):
    """Attacker values for seeds: the smallest sink value >= floor ("edge": a value
    just past the bound is the least likely to trip some other check on the way) and
    the largest ("max"). If nothing reaches floor, only the max is returned."""
    def opt(direction, with_floor):
        o = z3.Optimize()
        o.set(timeout=timeout_ms)
        for c, _ in f.def_constraints:
            o.add(c)
        for c, _, _ in cons:
            o.add(c)
        if strict:
            o.add(PASSTHRU)
        if with_floor:
            o.add(z3.UGE(f.value, z3.BitVecVal(floor, 64)))
        (o.minimize if direction == "min" else o.maximize)(f.value)
        if o.check() != z3.sat:
            return None
        m = o.model()
        sink = m.eval(f.value, model_completion=True).as_long()
        return {"sink_value": sink, "fields": necessary_fields(m, sink)}

    def necessary_fields(m, sink):
        """The witness's field values, minus every field the sink value does not need.

        A model assigns every field, including ones only constrained through free
        terms (a table lookup, a call): writing an arbitrary value for those into a
        seed would overwrite a value the template already gets right. With the sink
        value and every other field held at the witness, a field is dropped if it
        can still be 0, 1, a mid value and all-ones, i.e. the gates do not care
        what it is; it is kept if any probe fails (it is forced, or bounded, or
        must be nonzero) or the solver gives up."""
        vals = {}
        for d in m.decls():
            if d.name().startswith(("F:", "Q:")):
                vals.setdefault(d.name(), (d, m[d]))
        s = z3.Solver()
        s.set(timeout=min(timeout_ms, 2000))
        for c, _ in f.def_constraints:
            s.add(c)
        for c, _, _ in cons:
            s.add(c)
        if strict:
            s.add(PASSTHRU)
        s.add(f.value == z3.BitVecVal(sink, 64))
        lits = {}
        for name, (d, v) in vals.items():
            p = z3.Bool(f"fix:{name}")
            s.add(z3.Implies(p, d() == v))
            lits[name] = p
        keep = set(lits)
        for name in sorted(lits):
            d, _ = vals[name]
            w = d.range().size()
            probes = {0, 1, 1 << (w - 1), (1 << w) - 1}
            fixed = [lits[k] for k in keep - {name}]
            if all(s.check(fixed + [d() == z3.BitVecVal(p, w)]) == z3.sat for p in probes):
                keep.discard(name)
        # For each kept field, the unsigned range it may take with the others held: a
        # template whose value already lies inside keeps it (Z3 cannot see a table of
        # valid values, e.g. the NVLINK callback types, but the template can).
        fields = {}
        for name in sorted(keep):
            d, v = vals[name]
            fixed = [lits[k] for k in keep - {name}]
            lo = hi = v.as_long()
            for direction in ("min", "max"):
                o = z3.Optimize()
                o.set(timeout=min(timeout_ms, 2000))
                for c in s.assertions():
                    o.add(c)
                for p in fixed:
                    o.add(p)
                (o.minimize if direction == "min" else o.maximize)(d())
                if o.check() == z3.sat:
                    x = o.model().eval(d(), model_completion=True).as_long()
                    lo, hi = (x, hi) if direction == "min" else (lo, x)
            fields.setdefault(name.split("~")[0], {"value": v.as_long(), "lo": lo, "hi": hi})
        return fields

    out = []
    hi = opt("max", False)
    if hi is None:
        return out
    if hi["sink_value"] >= floor:
        lo = opt("min", True)
        if lo is not None and lo["sink_value"] != hi["sink_value"]:
            out.append({"label": "edge", "floor": floor, **lo})
    out.append({"label": "max", "floor": floor, **hi})
    return out


def write_seed_specs(results):
    """gates/seeds.json: one spec per (finding, witness, route) for syz-gateseed.

    A spec is a list of C-level field writes. The route (the GSP event number that
    reaches the source) becomes a write of rpc_message_header.function. Fields with
    no C struct (globals) and unmodelled calls are listed as assumptions; whether a
    field is attacker-writable is decided by the seed tool, which drops every field
    whose C struct has no syzkaller counterpart."""
    hdr = next((c for c in sorted(STRUCTS)
                if re.match(r"rpc_message_header_v", c) and "function" in STRUCTS[c]), None)
    specs, used = [], set()
    for r in results:
        for w in r.get("seed_witnesses", []):
            def is_src(key):
                return key.split(":", 2)[-1] == r["field"]
            writes, assumes, requires = [], [], {}
            for key, fv in sorted(w["fields"].items(), key=lambda kv: (not is_src(kv[0]), kv[0])):
                if key.startswith("Q:rxAvail"):
                    # the least rxAvail every kept msgqRxGetReadBuffer instant needs: the
                    # GSP must have published that many status-queue elements at once
                    requires["rx_avail_min"] = max(requires.get("rx_avail_min", 0), fv["lo"])
                    requires["rx_avail_max"] = RX_MSG_COUNT - 1
                    continue
                meta = FIELDS.get(key)
                if meta is None:
                    assumes.append(f"{key} = {fv['value']:#x}")
                    continue
                used.add(meta["ctype"])
                writes.append({"key": key, "ctype": meta["ctype"], "field": meta["field"],
                               "bits": meta["bits"], "value": fv["value"], "lo": fv["lo"],
                               "hi": fv["hi"], "source": is_src(key)})
            routes = r.get("routes") or [None]
            for rt in routes:
                sid = f"{r['flow']}-{r['index']:03d}-{w['label']}"
                pre = []
                if rt is not None and hdr is not None:
                    used.add(hdr)
                    if len(routes) > 1:
                        sid += f"-ev{rt[0]:x}"
                    pre = [{"key": f"route:{rt[1]}", "ctype": hdr, "field": "function", "bits": 32,
                            "value": rt[0], "source": False}]
                specs.append({
                    "id": sid, "smt2": r["smt2"], "verdict": r["verdict"], "sink": r["sink"],
                    "sink_src": r["sink_src"], "bound": r["bound"], "floor": w["floor"],
                    "sink_value": w["sink_value"], "route": rt[1] if rt else None,
                    "writes": pre + writes,
                    # rxAvail >= 1 holds for any message the driver receives at all
                    "requires": requires if requires.get("rx_avail_min", 0) > 1 else {},
                    "assumes": assumes + [f"{c}: {n}" for c, n in r["assumes_calls"]]
                               + [f"havoc {k}: {v}" for k, v in r["havoc"]],
                })
    structs = {c: [n for n, _ in sorted(STRUCTS.get(c, {}).items(), key=lambda kv: kv[1])] for c in sorted(used)}
    (OUT / "seeds.json").write_text(json.dumps({"specs": specs, "structs": structs}, indent=1))
    return len(specs)


def solve_with_retry(f, timeout_ms, bounds):
    res, cons = solve(f, timeout_ms, bounds)
    if res["verdict"] == "INFEASIBLE":
        g = f.clone(split_all=True)
        res2, cons2 = solve(g, timeout_ms, bounds)
        res2["context_split"] = True
        res2["infeasible_core_before_split"] = res.get("core", [])
        f, res, cons = g, res2, cons2
    write_smt2(f, cons, res)
    return res


def core_info(s, tracked):
    core = {str(c) for c in s.unsat_core()}
    out = [f"{label}  [{loc}]" for p, label, loc in tracked if str(p) in core]
    if "violation" in core:
        out.append("sink value > bound")
    return out


def witness(m, f):
    val = m.eval(f.value, model_completion=True).as_long()
    w = {"sink_value": hex(val)}
    for d in m.decls():
        n = d.name()
        if n.startswith(("F:", "G:", "Q:")):
            w[n.split("~")[0]] = hex(m[d].as_long())
    return w


def sink_cone(f):
    """Free leaves the sink value depends on (through SSA defs only)."""
    leaves, seen = set(), set()

    def walk(n, depth=0):
        if depth > 60 or not isinstance(n, list):
            return
        tag = n[0]
        if tag == "sym":
            key = n[3]
            if key in seen:
                return
            seen.add(key)
            d = f.defs.get(key)
            if d is None:
                leaves.add(key)
                return
            for kind, val in d["rows"]:
                if kind in ("def", "phi"):
                    walk(parse(val), depth + 1)
                elif kind == "havoc":
                    leaves.add(f"HAVOC {val}")
                elif kind == "outparam":
                    walk(parse(val), depth + 1)
                elif kind == "param":
                    linked = [a for (_, u, _, a) in f.links if f'"{key}"' in u]
                    if linked:
                        for a in linked:
                            walk(parse(a), depth + 1)
                    else:
                        leaves.add(f"param {val}")
        elif tag == "call":
            leaves.add(f"call {n[3]}()")
            for a in n[5:]:
                walk(a, depth + 1)
        elif tag == "opaque":
            leaves.add(f"opaque {n[3]}")
        else:
            for c in n[1:]:
                walk(c, depth + 1)

    walk(f.value_sx)
    return sorted(leaves)


def declare_consts(exprs):
    seen, out, todo = set(), [], list(exprs)
    while todo:
        e = todo.pop()
        if e.get_id() in seen:
            continue
        seen.add(e.get_id())
        if z3.is_const(e) and e.decl().kind() == z3.Z3_OP_UNINTERPRETED:
            out.append(f"(declare-const {e.sexpr()} {e.sort().sexpr()})")
        todo.extend(e.children())
    return sorted(set(out))


def write_smt2(f, cons, res):
    d = OUT / f.flow
    d.mkdir(parents=True, exist_ok=True)
    idx = res["index"] = len(list(d.glob("*.smt2"))) + 1
    path = d / f"{idx:03d}.smt2"
    res["smt2"] = str(path.relative_to(ROOT))
    s = z3.Solver()
    for c, _ in f.def_constraints:
        s.add(c)
    for c, _, _ in cons:
        s.add(c)
    decls = declare_consts([c for c, _ in f.def_constraints] + [c for c, _, _ in cons]
                           + ([z3.UGE(f.value, z3.BitVecVal(f.bound, 64))] if f.bound is not None else [f.value == f.value]))
    lines = [
        f"; {f.flow} finding {idx}: {res['verdict']}",
        f"; source {f.src_loc}  ({f.src_field})",
        f"; sink   {f.sink_loc}  [{f.kind}]  {res['sink_src']}",
        f"; bound  {f.bound}  ({f.bound_note})" if f.bound is not None else "; bound  none known",
        "; generated by gen_gates.py from codeql-gsp/GspGates.qll — run: z3 <this file>",
        "(set-option :produce-unsat-cores true)",
        *decls,
        "; ---- SSA definitions",
    ]
    for c, why in f.def_constraints:
        lines.append(f"; {why}")
        lines.append(f"(assert {c.sexpr()})")
    lines.append("; ---- gates (guard == polarity on the path)")
    for i, (c, label, loc) in enumerate(cons):
        lines.append(f"; g{i}: {label}  [{loc}]")
        lines.append(f"(assert (! {c.sexpr()} :named g{i}))")
    if f.bound is not None:
        lines.append("; ---- violation: sink value (zero/sign-extended to 64) >= bound")
        lines.append(f"(assert (! {z3.UGE(f.value, z3.BitVecVal(f.bound, 64)).sexpr()} :named violation))")
    else:
        lines.append("; ---- no bound known; sink value: " + " ".join(f.value.sexpr().split()))
    if f.havocs:
        lines.append("; uncomment to assume unmodelled callees leave out-parameters unchanged (strict check):")
        lines.append("; (assert assume_outparams_passthrough)")
    lines += ["(check-sat)", "(get-model)" if res["verdict"] != "INFEASIBLE" and res["verdict"] != "GUARDED" else "(get-unsat-core)"]
    path.write_text("\n".join(lines) + "\n")


# ------------------------------------------------------------------ report
def report(results):
    OUT.mkdir(exist_ok=True)
    (OUT / "summary.json").write_text(json.dumps(results, indent=1, default=str))
    L = ["# Generated Z3 gates — summary", "",
         "Verdicts: **VIOLATION** = gates passable and sink exceeds bound (witness given); "
         "**GUARDED** = gates prove the sink in-bounds (unsat core = the blocking gates); "
         "**INFEASIBLE** = gates contradict each other even with every local split per path node (unsat core shown); "
         "**UNBOUNDED-SINK** = no bound known, max value shown. "
         "Each # links to a runnable `z3 <file>.smt2`. Full detail (witness, assumed calls, havoc) in summary.json.", ""]
    by = defaultdict(list)
    for r in results:
        by[r["flow"]].append(r)
    for flow, rs in by.items():
        cnt = defaultdict(int)
        for r in rs:
            cnt[r["verdict"]] += 1
        L.append(f"## {flow} ({len(rs)} findings: " + ", ".join(f"{v} {k}" for k, v in sorted(cnt.items())) + ")")
        L.append("")
        L.append("| # | verdict | sink | kind | gates | bound | result | sink depends on |")
        L.append("|---|---|---|---|---|---|---|---|")
        for r in sorted(rs, key=lambda r: (r["verdict"], r["sink"])):
            if r["verdict"] == "VIOLATION":
                res = f"`{r['witness']['sink_value']}`"
            elif r["verdict"] == "UNBOUNDED-SINK":
                res = f"max `{hex(r['max_value'])}`" if isinstance(r.get("max_value"), int) else "max ?"
            elif "core" in r:
                res = "core: " + "; ".join(short(c, 70) for c in r["core"][:3])
            else:
                res = ""
            dep = ", ".join(short(x, 50) for x in r["sink_depends_on"][:3])
            L.append(f"| [{r['index']}]({r['smt2'].removeprefix('gates/')}) | {r['verdict']} | `{r['sink']}` | {r['kind']} | {r['n_gates']} | {r['bound'] if r['bound'] is not None else ''} | {res} | {dep} |")
        L.append("")
    (OUT / "summary.md").write_text("\n".join(L) + "\n")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--flows", default="Queue,Notify,Rpc")
    ap.add_argument("--timeout-ms", type=int, default=20000)
    a = ap.parse_args()
    bounds = load_bounds()
    if OUT.exists():
        for p in OUT.glob("*/*.smt2"):
            p.unlink()
    results = []
    for flow in a.flows.split(","):
        fs = load_flow(flow)
        print(f"[{flow}] {len(fs)} findings", file=sys.stderr)
        for f in fs:
            try:
                r = solve_with_retry(f, a.timeout_ms, bounds)
            except Exception as e:  # keep going; report the failure
                r = {"flow": flow, "sink": f.sink_loc, "source": f.src_loc, "verdict": f"ERROR {type(e).__name__}: {e}",
                     "kind": f.kind, "n_gates": len(f.guards), "bound": f.bound, "sink_depends_on": [], "index": 0, "smt2": ""}
            results.append(r)
            print(f"  {r['verdict']:<16} {r['sink']}  gates={r['n_gates']}", file=sys.stderr)
    report(results)
    n = write_seed_specs(results)
    print(f"wrote {OUT/'summary.md'} and {n} seed specs to {OUT/'seeds.json'}", file=sys.stderr)


if __name__ == "__main__":
    main()
