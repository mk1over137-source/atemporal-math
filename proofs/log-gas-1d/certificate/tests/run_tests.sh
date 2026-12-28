#!/usr/bin/env bash
# All tests (not part of the proof).   ./tests/run_tests.sh LOGDIR    LOGDIR = directory of a passed run, e.g. logs/run1
# Needs mpmath in addition.  Single process, a few minutes.  Last line: TESTS OK or TESTS NOT OK
set -u; cd "$(dirname "$0")/.." || exit 1
export PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=1; PY=${PYTHON:-python3}; LOG=${1:?directory of a passed run}; B=$(mktemp -d); trap 'rm -rf "$B"' EXIT; bad=0
FLAGS="-std=c++17 -ffp-contract=off"; t() { echo; echo "--- $1"; shift; "$@" || { bad=1; echo "^^^ NOT OK"; }; }
build() { mkdir -p "$B/$1"; for f in partA partB; do $2 $FLAGS $3 -o "$B/$1/$f" "$4/$f.cpp" || return 1; done; }
allint() { # runs the whole second program with the binaries in $B/$1 and compares the BOX lines with the log
  grep -v '^#' interval/regions.txt | while read -r p n k a b c d ng ny _; do "$B/$1/$p" "$n" "$k" "$a" "$b" "$c" "$d" "$ng" "$ny" 0 1; done > "$B/$1.txt"
  if grep -q FAILED "$B/$1.txt"; then echo "not certified"; return 1; fi
  if diff -q <(grep ^BOX "$B/$1.txt" | sort) <(cat "$LOG"/interval_*.log | grep ^BOX | sort) >/dev/null; then echo "all regions certified, same boxes as in the log"
  else echo "all regions certified, but other boxes than in the log"; return "$2"; fi; }
g++ $FLAGS -O2 -o "$B/test_interval" tests/test_interval.cpp && build gcc g++ -O2 interval || exit 1; cp "$B/gcc/partA" "$B/gcc/partB" "$B"
t "interval.h: + - * / sqrt exp log contain the exact values" "$PY" tests/test_interval.py "$B" 1 20000
t "enclosures of both programs contain 50-digit values" "$PY" tests/test_enclosures.py 11 55 "$B"
t "the same, other random numbers" "$PY" tests/test_enclosures.py 12 55 "$B"
t "false statements are not certified" "$PY" tests/test_false.py "$B"
t "damaged logs give FAILED" "$PY" tests/test_checker.py "$LOG"
build O0 g++ "-O0 -fsanitize=undefined" interval && t "second program without optimisation" allint O0 1
if command -v clang++ >/dev/null; then build clang clang++ -O2 interval && t "second program with another compiler" allint clang 1; fi
mkdir "$B/src"; cp interval/*.h interval/*.cpp "$B/src/"; sed -i 's/EP=2.3e-16,/EP=1e-13,/' "$B/src/interval.h"; grep -q 'EP=1e-13,' "$B/src/interval.h" || bad=1
build wide g++ -O2 "$B/src" && t "second program with a 400 times larger rounding margin" allint wide 0
echo; if [ $bad = 0 ]; then echo "TESTS OK"; else echo "TESTS NOT OK"; exit 1; fi
