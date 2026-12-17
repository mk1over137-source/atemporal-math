#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
if test -e FROZEN.sha256; then echo "Already frozen"; exit 1; fi
python3 prepare.py
box="$(mktemp -d)"
cp train.jsonl.gz target.json predict.py "$box/"
(cd "$box" && python3 -I predict.py)
mv "$box/predictions.json" .
shasum -a 256 protocol.md Query.lean query.json prepare.py predict.py freeze.sh train.jsonl.gz target.json predictions.json > FROZEN.sha256
shasum -a 256 FROZEN.sha256
date -u > frozen-at.txt
