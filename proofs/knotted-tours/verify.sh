#!/bin/sh
# Check the hashes, fetch the pinned Mathlib and verify the four Lean projects.
set -e
cd "$(dirname "$0")"
if command -v sha256sum >/dev/null 2>&1; then sha256sum -c SHA256SUMS; else shasum -a 256 -c SHA256SUMS; fi
# The four projects pin the same packages, so one download is enough.
(cd jones-lean && lake exe cache get)
for project in jones-lean estimator-lean decay-lean spatial-lean; do
  if [ ! -e "$project/.lake/packages" ]; then
    mkdir -p "$project/.lake"
    ln -s ../../jones-lean/.lake/packages "$project/.lake/packages"
  fi
  (cd "$project" && python3 -I -B verify.py)
done
