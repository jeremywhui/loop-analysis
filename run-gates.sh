#!/bin/bash
# Regenerate the gates: CodeQL database -> gate queries -> JSON export -> Z3 (gen_gates.py).
#
# Usage: ./run-gates.sh [extra gen_gates.py args, e.g. --timeout-ms 40000]
#
# Environment (all optional):
#   CODEQL      CodeQL CLI       (default: codeql-dist/codeql/codeql, else `codeql` on PATH)
#   PYTHON      Python with z3   (default: .venv/bin/python)
#   DB          CodeQL database  (default: gsp-db)
#   DRIVER_SRC  open-gpu-kernel-modules checkout; only needed when $DB does not exist yet
#   FLOWS       flows to run     (default: Queue,Notify,Rpc)
#
# Writes gates-out/<Flow>.{bqrs,json}, gates-out/Layout.{bqrs,json}, gates-out/run.log
# and gates/ (seeds.json, summary.md, summary.json, <Flow>/<n>.smt2, layout.json,
# layout.md).
set -euo pipefail
ROOT=$(cd "$(dirname "$0")" && pwd)
cd "$ROOT"

if [ -z "${CODEQL:-}" ]; then
  if [ -x codeql-dist/codeql/codeql ]; then CODEQL=$ROOT/codeql-dist/codeql/codeql
  else CODEQL=$(command -v codeql || true); fi
fi
[ -n "$CODEQL" ] && [ -x "$CODEQL" ] || { echo "CodeQL CLI not found; set CODEQL=/path/to/codeql" >&2; exit 1; }
PYTHON=${PYTHON:-$ROOT/.venv/bin/python}
"$PYTHON" -c "import z3" 2>/dev/null || { echo "$PYTHON cannot import z3; see README (pip install z3-solver)" >&2; exit 1; }
DB=${DB:-$ROOT/gsp-db}
FLOWS=${FLOWS:-Queue,Notify,Rpc}

# gen_gates.py reads source lines for its reports from a hardcoded SRC path.
SRC=$("$PYTHON" -c "import ast,sys
for n in ast.parse(open('gen_gates.py').read()).body:
    if isinstance(n, ast.Assign) and getattr(n.targets[0], 'id', '') == 'SRC':
        print(n.value.args[0].value)")
[ -d "$SRC" ] || { echo "gen_gates.py SRC=$SRC does not exist; edit SRC in gen_gates.py to your driver checkout" >&2; exit 1; }

mkdir -p gates-out
log() { echo "[$(date '+%F %T')] $*" | tee -a gates-out/run.log >&2; }

# 1. CodeQL database (only if missing)
if [ ! -d "$DB" ]; then
  [ -n "${DRIVER_SRC:-}" ] || { echo "$DB missing; set DRIVER_SRC to build it" >&2; exit 1; }
  log "creating $DB from $DRIVER_SRC (build-driver.sh)"
  "$CODEQL" database create "$DB" --language=cpp --source-root="$DRIVER_SRC" \
    --command="$ROOT/build-driver.sh" >>gates-out/run.log 2>&1
fi

# 2. Gate queries -> JSON
for f in ${FLOWS//,/ }; do
  log "query $f"
  "$CODEQL" query run --database="$DB" --output="gates-out/$f.bqrs" "codeql-gsp/Gates$f.ql" >>gates-out/run.log 2>&1
  "$CODEQL" bqrs decode --format=json --output="gates-out/$f.json" "gates-out/$f.bqrs"
done

# 3. Z3
log "gen_gates.py --flows $FLOWS $*"
"$PYTHON" gen_gates.py --flows "$FLOWS" "$@"

# 4. Layout: queue structs plus every sink-field struct in the new seeds.json
log "layout"
"$PYTHON" gen_layout.py names
"$CODEQL" query run --database="$DB" --output=gates-out/Layout.bqrs codeql-gsp/Layout.ql >>gates-out/run.log 2>&1
"$CODEQL" bqrs decode --format=json --output=gates-out/Layout.json gates-out/Layout.bqrs
"$PYTHON" gen_layout.py
log "done: gates/summary.md, gates/seeds.json, gates/layout.md"
