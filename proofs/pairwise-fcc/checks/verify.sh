#!/usr/bin/env bash
# Run on a disposable extraction, after building the pinned dependencies.
set -euo pipefail
cd "$(dirname "$0")/.."
root=$PWD
args=(--lint)
if (( $# )); then
    if [[ $# != 2 || $1 != --resume || -z ${2:-} ]]; then
        echo "Usage: bash checks/verify.sh [--resume DIR]" >&2
        exit 2
    fi
    folder=$2
    [[ $folder = /* ]] || folder=$root/$folder
    args+=(--resume "$folder")
fi
export LEAN_JOBS="${LEAN_JOBS:-1}" LEAN_NUM_THREADS=1
case "$LEAN_JOBS" in
    1|2|3|4) ;;
    *) echo "LEAN_JOBS must be 1, 2, 3 or 4" >&2; exit 2 ;;
esac
unset LEAN_VERIFY_CACHE FCC_SECOND_STAGE_READY LEAN_PATH LEAN_SRC_PATH ELAN_TOOLCHAIN
mkdir -p logs
out=$(mktemp -d "$root/logs/fresh.XXXXXXXX")
printf 'Verification logs in %s\n' "$out"
status=0
(cd lean && lake env python3 -IB ../checks/drivers/verify_lean.py "${args[@]}") \
    >"$out/check.log" 2>"$out/check-errors.log" || status=$?
printf '%s\n' "$status" >"$out/check.status"
if (( status )); then
    tail -n 25 "$out/check-errors.log" >&2
    exit "$status"
fi
tail -n 1 "$out/check.log"
