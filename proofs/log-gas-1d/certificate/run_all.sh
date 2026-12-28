#!/usr/bin/env bash
# Runs both programs completely and checks the logs.   The last line of the output is PASSED or FAILED.
#   ./run_all.sh [DIR]      DIR = new directory for the logs (default: logs/run_<date>)
# Environment:  JOBS=4 (processes at the same time)   PYTHON=python3   CXX=g++   SLICE_TIMEOUT=7200 (seconds)
#               RESUME=1  continue an interrupted run in DIR: slices that ended with exit code 0 are kept
#                         (refused if the sources have changed since the run was started)
# All decisions are taken by check_logs.py from the logs alone.  A slice that is missing, stopped, killed, or that leaves a
# box undecided makes the result FAILED.
set -u -o pipefail
cd "$(dirname "$0")" || { echo FAILED; exit 1; }
fail() { echo "ERROR $*"; echo FAILED; exit 1; }
OUT=${1:-logs/run_$(date +%Y%m%d_%H%M%S)}; JOBS=${JOBS:-4}; PYTHON=${PYTHON:-python3}; CXX=${CXX:-g++}; SLICE_TIMEOUT=${SLICE_TIMEOUT:-7200}
CXXFLAGS="-std=c++17 -O2 -ffp-contract=off"
export OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 LC_ALL=C OUT SLICE_TIMEOUT RESUME=${RESUME:-0}
SRC="run_all.sh check_logs.py arb/*.py interval/*.h interval/*.cpp interval/*.txt"

if [ "$RESUME" = 1 ] && [ -d "$OUT" ]; then sha256sum -c --quiet "$OUT/sources.sha256" || fail "sources changed, cannot resume"
else [ -e "$OUT" ] && fail "$OUT exists already"; mkdir -p "$OUT" || fail "cannot create $OUT"; sha256sum $SRC > "$OUT/sources.sha256"; fi

# versions, and a check that the needed library is there
{ date -u +"date %Y-%m-%d %H:%M UTC"; uname -srm; "$CXX" --version | head -n 1; echo "flags $CXXFLAGS"
  "$PYTHON" -c 'import sys, flint; print("python", sys.version.split()[0]); print("python-flint", flint.__version__, "FLINT", flint.__FLINT_VERSION__)'
} > "$OUT/versions.txt" 2>&1 || fail "python-flint is missing (pip install python-flint)"

BIN=$(mktemp -d) || fail mktemp; trap 'rm -rf "$BIN"' EXIT; export BIN
"$CXX" $CXXFLAGS -o "$BIN/partA" interval/partA.cpp && "$CXX" $CXXFLAGS -o "$BIN/partB" interval/partB.cpp || fail "compilation"

# plan: one line per slice:  program region i n command
{ grep -v '^#' interval/regions.txt | while read -r prog name kind g0 g1 y0 y1 ng ny n; do
    for ((i=0; i<n; i++)); do echo "interval $name $i $n $BIN/$prog $name $kind $g0 $g1 $y0 $y1 $ng $ny $i $n"; done; done
  "$PYTHON" arb/run_slice.py --list | while read -r prog name i n _; do echo "arb $name $i $n $PYTHON arb/run_slice.py $name $i $n"; done
} > "$BIN/plan" || fail plan
sed "s#$BIN/#bin/#" "$BIN/plan" > "$OUT/plan.txt"

one_slice() { # program region i n command...
  local log="$OUT/$1_$2_$3_$4.log"
  if [ "$RESUME" = 1 ] && [ -f "$log" ] && [ "$(tail -n 1 "$log")" = "EXIT 0" ]; then return 0; fi
  timeout "$SLICE_TIMEOUT" "${@:5}" > "$log" 2>&1; local rc=$?
  echo "EXIT $rc" >> "$log"; echo "$(tail -n 2 "$log" | head -n 1) exit=$rc"
}
export -f one_slice
echo "logs in $OUT, $(wc -l < "$BIN/plan") slices, $JOBS processes"
echo "processes $JOBS" >> "$OUT/versions.txt"; T0=$(date +%s)
xargs -P "$JOBS" -L 1 bash -c 'one_slice "$@"' _ < "$BIN/plan"
echo "slices finished after $(($(date +%s)-T0)) seconds" >> "$OUT/versions.txt"

if "$PYTHON" check_logs.py "$OUT" > "$OUT/summary.txt" 2>&1 && [ "$(tail -n 1 "$OUT/summary.txt")" = PASSED ]; then cat "$OUT/summary.txt"; exit 0; fi
cat "$OUT/summary.txt"; echo FAILED; exit 1
