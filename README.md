# loop-analysis

Static analysis of the NVIDIA open GPU kernel driver's GSP message paths, under a
malicious-GPU threat model. CodeQL finds source → sink paths from GSP-controlled data
(the status queue, RPC payloads, notifier events) to memory accesses; `gen_gates.py`
turns each path's branch conditions ("gates") into Z3 and decides whether a GSP-chosen
value can pass them and still overflow the sink.

The output, `gates/seeds.json`, is consumed by the fuzzing loop (`~/loop`): every round,
StepStone-fuzzer's `tools/syz-gateseed` patches the solved field values into copies of
the agent's seed programs.

```
driver source ──build-driver.sh──► CodeQL DB (gsp-db) ──codeql-gsp/Gates*.ql──► gates-out/*.json
                                                                                    │
                                          gates/  ◄──gen_gates.py + Z3──────────────┘
                     (seeds.json, summary.md, summary.json, <Flow>/<n>.smt2)
```

If you only need the specs, `gates/seeds.json` and `gates/summary.md` are committed;
nothing below is required.

## Requirements

| | Version used | Notes |
|---|---|---|
| [open-gpu-kernel-modules](https://github.com/NVIDIA/open-gpu-kernel-modules) | `560.35.03` | All file:line references in `gates/` are against this tag |
| Linux kernel tree the driver builds against | 6.8 | Passed as `SYSSRC` in `build-driver.sh` |
| [CodeQL CLI bundle](https://github.com/github/codeql-action/releases) | 2.27.3 (`codeql/cpp-all` 12.3.0) | Unpack into `codeql-dist/` (ignored by git) or put `codeql` on `PATH` |
| Python + `z3-solver` | Python 3.14, z3 5.3.3 | |

## Setup

```bash
python3 -m venv .venv && .venv/bin/pip install z3-solver==5.3.3
```

Then point three hardcoded paths at your checkouts:

- `build-driver.sh`: the driver directory (`cd ...`) and the kernel tree (`SYSSRC=...`)
- `gen_gates.py`: `SRC = Path(...)`, the driver checkout (used to quote source lines in reports)

## Running

```bash
# First run: builds the CodeQL database (~2.3 GB, one driver build) — then queries and solves
DRIVER_SRC=/path/to/open-gpu-kernel-modules ./run-gates.sh

# Later runs reuse gsp-db/
./run-gates.sh
./run-gates.sh --timeout-ms 40000      # extra args go to gen_gates.py
```

`run-gates.sh` honours `CODEQL`, `PYTHON`, `DB`, `DRIVER_SRC` and `FLOWS` (see its
header). Each query takes about 2 minutes to evaluate; progress and CodeQL output go
to `gates-out/run.log`.

`FLOWS=Queue ./run-gates.sh` runs one flow, but `gen_gates.py` rewrites `gates/` from
the flows it was given, so `seeds.json` will then hold only that flow's specs. Run all
three before handing `gates/` to the loop.

To change the driver version, delete `gsp-db/` and rerun with `DRIVER_SRC` set.

## Layout

| Path | What it is |
|---|---|
| `codeql-gsp/GspGates.qll` | Exports each path's gates, definitions and fields as S-expressions |
| `codeql-gsp/Gates{Queue,Notify,Rpc}.ql` | One query per source family |
| `codeql-gsp/Gsp*.ql`, `GspTaint.qll` | Earlier taint queries (results in `gsp-*.csv`, `*.sarif`) |
| `gate_bounds.json` | Hand-written sink bounds (buffer sizes) with source citations |
| `gen_gates.py` | Z3 model and solver; the docstring documents what is modelled |
| `checksum_z3.py` | Proof that the GSP can always make `_checkSum32` return 0 (why it is modelled as free) |
| `gates/summary.md` | Verdict per finding: `VIOLATION`, `UNBOUNDED-SINK`, `GUARDED`, `INFEASIBLE` |
| `gates/seeds.json` | Witness field values per VIOLATION / UNBOUNDED-SINK finding, for `syz-gateseed` |
| `gates/<Flow>/<n>.smt2` | Standalone Z3 query per finding (`z3 file.smt2`); regenerated, not committed |

## Reading the verdicts

`INFEASIBLE` and `GUARDED` (UNSAT) hold for every behaviour of the unmodelled calls.
`VIOLATION` (SAT) is a candidate: its witness may depend on the assumptions listed
under `assumes` in `seeds.json`, so confirm it dynamically before reporting.
