# Sharp Lieb–Oxford and free-energy bounds for the one-dimensional log gas

Lean 4 formalization and programs · [Mohan Kolli](https://orcid.org/0009-0008-0270-2045) · Version 1.0.0 · 2026-12-27 · [doi:10.5281/zenodo.25693577](https://doi.org/10.5281/zenodo.25693577)

This archive accompanies the paper of the same title and its supplement, *Independent weights and related estimates for the one-dimensional log gas*. For $N$ random points on the line or the circle that repel through the logarithm of their distance, the paper proves the sharp Lieb–Oxford bound for the interaction energy in terms of the summed one-particle density, and the sharp free-energy bound at every inverse temperature $\beta>0$, with all cases of equality.

## What Lean proves

| Paper | Declaration |
| --- | --- |
| Theorem 1, the sharp bound for the energy, on the line and on the circle | `theoremL_line`, `theoremL_circle` in [LogGas](lean/LogGas.lean) |
| The two discriminant inequalities of Section 7 | [LogGas/Discriminant.lean](lean/LogGas/Discriminant.lean) |
| Theorems 2 and 3, the free-energy bounds for every $N$ and $\beta>0$ | `line_free_energy`, `circle_free_energy` in [Thermal](lean/Thermal.lean) |
| The constants in these bounds cannot be improved | `line_optimal`, `circle_optimal` |
| The cases of equality, in the circle chart | `line_free_energy_eq_iff`, `circle_free_energy_eq_iff`, `realize_profiles` |
| Theorem S8 of the supplement, stability below $\beta=2$, with constants that are not explicit | `Thermal.Stability.centred`, `circle_stability`, `line_stability` |

**Not proved in Lean.** The classification of equality in Theorem 1, the exact deficit, the equality cases of Lemma 2.3, Corollary 4 and Theorem 7, the results of Section 7 other than the two discriminant inequalities, and the stability results of Section 8 of the paper are not formalised. In the supplement only Theorem S8 is formalised. Theorem S9 on the critical threshold is proved on paper, and the proof of Lemma S2.14 uses the interval programs below. The passage from the circle chart to the geometric wording of the theorems is explained in the paper. The [guide to the proof](lean/README.md) states the theorems, lists the files and says what each one does.

## Reproduce the proofs

Install Git, [elan](https://github.com/leanprover/elan) and Python 3.11 or later. The script needs a POSIX shell, so on Windows use WSL. Extract the ZIP into an empty directory and run

```sh
sh verify.sh
```

The script checks the hashes and lets Lake fetch the pinned Mathlib with its compiled files, which needs network access and several gigabytes. It then runs the [verifier](lean/verify.py), which copies the sources to a new temporary directory, builds the 194 modules of both libraries, rejects every warning, replays all modules in the kernel with LeanChecker and audits the axioms of 1,357 named declarations and fields of the Thermal library. For the LogGas library the build prints the axioms of its 25 main theorems, among them both forms of Theorem 1, and the script checks them. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. On a recent desktop computer with the compiled Mathlib already in Lake's cache the run took about a quarter of an hour. The kernel replay needs about 13 GB of memory. The logs of the reference run are in [lean/verified](lean/verified/).

[Lean 4.37.1](https://github.com/leanprover/lean4/tree/v4.37.1) and [Mathlib 58f6e1a](https://github.com/leanprover-community/mathlib4/commit/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) are pinned.

## Interval programs

The folder [certificate](certificate/) holds the computer part of the proof of Lemma S2.14 of the supplement, which is used only for three particles in the problem of independent weights. Two programs verify the same inequalities with interval arithmetic, one in Python with the library Arb and one in C++. Either is enough. A third program checks from the logs, in rational arithmetic, that the boxes cover the whole domain. The [instructions](certificate/README.md) say how to run them again, which takes about ten minutes on four cores, and what they do not check. Nothing in this folder is formalised in Lean, and no theorem of the main paper depends on it.

## Credit and licensing

Use [CITATION.cff](CITATION.cff) for this version. The [Apache License 2.0](LICENSE) covers the software. The paper and its supplement are distributed separately. See [NOTICE](NOTICE).

Mohan Kolli directed the work. Anthropic's Claude generated the LogGas library, the script verify.sh, the interval programs and their tests. OpenAI Codex generated the Thermal library and its verification scripts. No human specialist has reviewed them.
