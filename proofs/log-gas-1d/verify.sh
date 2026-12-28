#!/bin/sh
# Checks the hashes of this archive and rebuilds every Lean proof.
# Needs Git, elan and Python 3.11 or later, and network access for Mathlib.
set -eu
cd "$(dirname "$0")"
python3 -c 'import sys; sys.exit(sys.version_info < (3, 11))' || { echo "Python 3.11 or later is needed."; exit 1; }
command -v lake >/dev/null 2>&1 || { echo "Lake is needed. Install elan."; exit 1; }
if command -v sha256sum >/dev/null 2>&1; then SUM="sha256sum"
elif command -v shasum >/dev/null 2>&1; then SUM="shasum -a 256"
else echo "sha256sum or shasum is needed."; exit 1; fi
$SUM -c SHA256SUMS >/dev/null || { echo "A file of the archive has changed."; exit 1; }
echo "Hashes of the archive agree."
cd lean
$SUM -c verified/SOURCES.sha256 >/dev/null || { echo "A Lean source has changed."; exit 1; }
lake exe cache get
OUT=$(mktemp -d)
python3 -IB verify.py "$OUT"
diff -u verified/SOURCES.sha256 "$OUT/SOURCES.sha256"
# The verifier audits the axioms of the Thermal library. The LogGas library prints
# the axioms of its 25 main theorems during the build; they are checked here.
N=$(grep -c "depends on axioms" "$OUT/build.log" || true)
BAD=$(grep "depends on axioms" "$OUT/build.log" | grep -vc "\[propext, Classical.choice, Quot.sound\]" || true)
if [ "$N" -ne 25 ] || [ "$BAD" -ne 0 ]; then echo "Axiom check of the LogGas library failed."; exit 1; fi
echo "LogGas: $N theorems, only propext, Classical.choice, Quot.sound"
echo "All proofs verified. The logs are in $OUT"
