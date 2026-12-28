# Reproducing the Lean verification

Use a new extraction on a UTF-8 macOS or Linux system with Bash, Git, Python 3.11 or later, Elan and sufficient disk space for Mathlib and temporary object files. The Python checks use the standard library. Allow several hours. Keep the toolchain, dependencies, source files and drivers fixed throughout the run.

## Full check

From the directory containing `lean/` and `checks/`, run the following in Bash.

```bash
set -euo pipefail
unset ELAN_TOOLCHAIN LEAN_PATH LEAN_SRC_PATH
shasum -a 256 -c SHA256SUMS --quiet
python3 -IB checks/inventory.py --source-only
(cd lean && python3 -IB ../checks/signatures.py --emit) | cmp - logs/CheckTargets.lean
(cd lean && LEAN_NUM_THREADS=1 lake build Mathlib)
LEAN_JOBS=1 bash checks/verify.sh
```

On systems with GNU coreutils use `sha256sum --quiet -c SHA256SUMS` for the first check. Dependency preparation may fetch sources, binary caches and the toolchain. Keep [the manifest](../lean/lake-manifest.json) unchanged. The pins are Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`) and Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The driver checks the Lean version string, manifest and configuration, dependency revisions and tracked Git changes. Compare the first line of a new transcript with the pinned compiler commit. The offline inventory also checks that commit for the archived run. The full verification uses a fresh temporary build and the manifest libraries in this extraction, together with Lean's own library. Set `TMPDIR` to choose a large temporary filesystem if necessary.

**Memory.** A separate Linux build of the preceding sources reported up to about 8 GB for one large certificate job. Concurrent jobs can exceed the available memory on a 15–16 GB machine. Start with one worker, the default. This figure is an estimate and peak usage can vary. The wrapper accepts 1–4 workers. It sets `LEAN_NUM_THREADS=1` and uses `-j2` for each Lean compilation. New jobs may be delayed on macOS where the system pressure indicator is available. Elsewhere there is no automatic memory guard. The recorded run used four workers on a Mac with 128 GiB of RAM and prebuilt dependencies.

## What a pass means

Each invocation writes a new directory under `logs/fresh.XXXXXXXX/`. Read its own `check.log`, `check-errors.log` and `check.status`. Require exit code zero, the complete audit and a final line reading `Kernel replay passed for 645 modules.` Partial output does not establish completion.

1. [verify_lean.py](drivers/verify_lean.py) checks the Lake roots, local imports and source restrictions. The token screen in [lean_quality.py](drivers/lean_quality.py) is a heuristic.
2. The driver compiles every source in dependency order with warnings as errors and both implicit-variable options disabled. Temporary input copies append only `#lint` and `#lint only unusedArguments`. Both passes must succeed. The logged hashes identify the source bytes before those two queries.
3. [signatures.py](signatures.py) checks the nine archived specifications against their digest and compares declarations with the working statements. The generated [queries](../logs/CheckTargets.lean) check binders, typed applications and 587 public axiom reports. [AuditDeclarations.lean](drivers/AuditDeclarations.lean) checks transitive axiom dependencies across 71,468 local declarations, including generated declarations. The log lists 46,610 source theorem rows. Only `propext`, `Classical.choice` and `Quot.sound` are permitted.
4. A separate LeanChecker invocation calls `replayFromImports` for each of the 645 named modules, including the 324 PieceB modules. The driver rechecks inputs at the end. The procedure trusts the Lean toolchain and installed dependency artifacts. It does not recompile or replay all of Mathlib from source.
5. The [offline inventory](inventory.py) checks the shipped transcript, inputs and all replay names, matching the signature and declaration sections byte for byte against their reference digests. It makes no calls to Lean. [Negative tests](test_inventory.py) remove, duplicate or alter parts of the transcript in memory. The inventory concerns this archive. For a new run, inspect its own evidence separately.

## Optional local checkpoints

After a resource interruption, `LEAN_JOBS=1 bash checks/verify.sh --resume ../fcc-checkpoints` enables a local checkpoint directory. Use that same flag from the outset to create reusable checkpoints. Use only checkpoints generated locally by the trusted driver. The [checkpoint code](drivers/resume.py) validates inputs and cached objects. The signature check, declaration audit and separate replays still run. Checkpoint runs have a different transcript header and are excluded from the archived clean-run check. The bundled log used no checkpoints.
