#!/bin/sh
# Check the hashes, fetch the pinned Mathlib and verify the Lean proofs.
set -e
cd "$(dirname "$0")"
if command -v sha256sum >/dev/null 2>&1; then sha256sum -c SHA256SUMS; else shasum -a 256 -c SHA256SUMS; fi
cd lean
lake update
lake exe cache get
lake env python3 -I -B ../verify_lean.py
