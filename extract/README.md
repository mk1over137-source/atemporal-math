# Rebuild the graph exports

This optional path regenerates the public experiment files from two pinned Lean builds. To reproduce the scores directly, use the [release instructions](../README.md) instead.

Use Python 3.11+, Git, curl, Bash and the two Lean toolchains on a Unix-like host. Allow several gigabytes for each compiler, build cache and working tree. Start in a clean, disposable environment. A fresh Mathlib build can need substantially more space than the release data.

**Trust boundary.** Review the pinned sources, compiler and cache provider before proceeding. The Mathlib reader loads compiled modules and executes Lean initializers. The RH reader deserializes compiled data, including private declarations. Hashes identify the files used in this experiment. They do not establish that a binary is safe, that it came from a particular source or that the kernel checked its proof. The scripts never install toolchains. The fetch command only downloads data. Unpacking and running the readers are separate steps.

## 1. Prepare the workspace

From the root of this repository, in one shell, choose a new directory for your run. The commands create ignored files under `.cache`. Packing replaces same-named files in the specified output directory.

```bash
repo="$PWD"
mkdir -p .cache
run="$(mktemp -d "$repo/.cache/rebuild-XXXXXXXX")"
```

Throughout the instructions `lean` refers to the executable from the indicated installation. If using a toolchain manager, install or select each version before running the commands that need it.

## 2. Export the earlier Mathlib graph

Use [Mathlib at 0df444a3](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with Lean 4.33.1. A dedicated checkout avoids changes to other projects. Check the revision and review the project before running any Lake command.

```bash
git clone --no-checkout https://github.com/leanprover-community/mathlib4.git "$run/mathlib"
git -C "$run/mathlib" checkout --detach 0df444a360eaa60ab8c11dca51a86af692955474
```

The next block uses Mathlib’s upstream cache. To compile the library from source, use `lake build Mathlib` in place of `lake exe cache get`. Follow the pinned [Mathlib setup instructions](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/README.md) if the cache expires.

```bash
(
  set -e
  cd "$run/mathlib"
  lake exe cache get
  lake env bash "$repo/extract/lean-reader.sh" MathlibGraph "$run/early"
)
python3 extract/pack.py mathlib "$run/early" "$run/rebuilt"
cmp "$run/rebuilt/target.json" experiments/riemann/target.json
```

[The Mathlib reader](MathlibGraph.lean) unfolds the proposition once and omits its declaration. It retains located, non-internal theorems, definitions, inductives and opaque declarations in Mathlib. [The packer](pack.py) filters out declarations depending on axioms outside propext, Quot.sound and Classical.choice. It hashes each Lean name prefixed with `lean4:` and keeps the first 16 hexadecimal SHA-256 digits. It uses the same ordering for both output streams.

* `train.jsonl.gz` contains 313,107 rows, including 251,931 theorems. Each row has `id`, `kind`, `symbols` for type references and `uses` for theorem-to-theorem proof references. Lists are sorted and deduplicated. Self references and out-of-scope targets are dropped.
* `labels.jsonl.gz` contains the corresponding `id`, `name`, `path` and one-based `line`. Withhold this file, intermediate files, source trees and all later material during prediction.
* `target.json` has 15 opaque IDs in `query` and the zeta ID in `focus`. The published ranker receives only this file and the training stream.

## 3. Read the held-out RH build

Use Lean 4.37.0. The [community revision 6825a872](https://github.com/leanprover-community/riemann-hypothesis/tree/6825a87285a4e3f7504c68d78a5963a2c93ed67c) has a separate [upstream build receipt](https://rh-cache.taucetiproject.org/grh-lean/grh/inputs/070a5a04c6bd95c74cb38c64a9a849f28daa8989330f5146b623e45894a6626d.json). Its manifest digest and input fingerprint are fixed in [rh_cache.py](rh_cache.py). Only perform this step when the held-out proof may be revealed.

```bash
python3 extract/rh_cache.py fetch "$run/ci"
```

This retrieves the manifest and 819 module artifacts, approximately 110 MiB. Rerunning resumes a partial transfer. If you have an offline cache, put the original manifest under `$run/ci/ci-modules.jsonl.gz` and each artifact under the `.ltar` filename in that manifest. The next step checks all hashes again. Use a fresh output directory for unpacking.

```bash
lean --version
python3 extract/rh_cache.py unpack "$run/ci" "$run/held-out"
bash extract/lean-reader.sh RiemannGraph "$run/held-out"
python3 extract/pack.py rh "$run/held-out" "$run/rebuilt"
```

[The RH reader](RiemannGraph.lean) takes private data first and records distinct constants from each type and value. The packer reads declaration positions from the matching `.ilean` files. The output `rh-terms.jsonl.gz` keeps all 61,518 occurrences of 61,094 names, including repeated names across modules. Line numbers are one-based. Missing locations are null. References into other projects are terminal.

This route depends on the cache provider retaining the original artifacts. The release graph remains usable if they disappear. Independently rebuilding the full proof from Lean sources is a separate undertaking described in the [upstream guide](https://github.com/leanprover-community/riemann-hypothesis/blob/6825a87285a4e3f7504c68d78a5963a2c93ed67c/README.md).

## 4. Compare with the release

```bash
python3 -m mathatlas reproduce --data "$run/rebuilt" --rebuilt
```

Compare uncompressed SHA-256 digests with [the manifest](../data/manifest.json). Gzip output can vary across compression libraries. Preserve the frozen manifest when investigating a discrepancy.

The native readers and packer were tested on Apple Silicon with the pinned Mathlib cache and RH build artifacts. The two training streams, target and RH terms matched the published files byte for byte in that environment. A fresh network installation and a full source build were outside that check.
