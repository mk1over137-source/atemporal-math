#!/usr/bin/env bash
# Run with the selected Lean toolchain on PATH. The Mathlib pass also needs
# LEAN_PATH from the trusted, built Mathlib checkout.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
if [[ $# -ne 2 || ! $1 =~ ^(MathlibGraph|RiemannGraph)$ ]]; then
  echo "Usage: $0 {MathlibGraph|RiemannGraph} WORK_DIRECTORY" >&2
  exit 2
fi
name=$1
if [[ $name == MathlibGraph ]]; then
  # Run from the dedicated upstream checkout with its own trusted environment.
  if [[ ! -f Mathlib.lean || $(git rev-parse HEAD) != 0df444a360eaa60ab8c11dca51a86af692955474 ]]; then
    echo "Expected the pinned Mathlib checkout as working directory." >&2
    exit 1
  fi
  git diff --quiet HEAD -- Mathlib.lean Mathlib lake-manifest.json lean-toolchain
fi
mkdir -p "$2"
work=$(cd "$2" && pwd)
version=4.33.1
if [[ $name == RiemannGraph ]]; then version=4.37.0; fi
if [[ $(lean --version) != "Lean (version $version,"* ]]; then
  echo "Expected Lean $version on PATH." >&2
  exit 1
fi
export LEAN_SYSROOT="$(lean --print-prefix)"
"$LEAN_SYSROOT/bin/lean" --root="$src" -c "$work/$name.c" "$src/$name.lean"
"$LEAN_SYSROOT/bin/leanc" -leanshared -Wl,-rpath,"$LEAN_SYSROOT/lib/lean" -O2 \
    -o "$work/$name" "$work/$name.c"
if [[ $name == MathlibGraph ]]; then
  "$work/$name" "$work/mathlib.jsonl" "$work/query.json"
else
  cd "$work/lib"
  "$work/$name" "$work/files.txt" "$work/rh.jsonl"
fi
