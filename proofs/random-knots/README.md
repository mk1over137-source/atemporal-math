# Limit laws for finite type invariants of random knots

Lean 4 formalization and programs · [Mohan Kolli](https://orcid.org/0009-0008-0270-2045) · Version 1.0.0 · 2026-12-25 · [doi:10.5281/zenodo.25642618](https://doi.org/10.5281/zenodo.25642618)

This archive accompanies the paper of the same title. The paper proves that a knot invariant of finite type and order at most $m$, divided by $n^m$, converges in law with all moments on random petal diagrams, on random grid diagrams and on random polygons. For petal diagrams this is Conjecture 5 of [Even-Zohar, Hass, Linial and Nowik](https://arxiv.org/abs/1411.3308).

## What Lean proves

| Paper | Declaration |
| --- | --- |
| Theorem 1(a) for petal diagrams and one invariant: convergence in law and of all moments | [`Petal.petal_limit_law`](lean/PetalTheorem.lean) |
| Proposition 8: the means are polynomials in $n$ | [`Petal.IsFiniteType.mean_eq` and `moment_eq`](lean/PetalMean.lean) |

**Not proved here.** Knots, isotopy and finite type invariants are not defined in Lean. The invariant is any family of real functions of the crossing choices in the star-shaped diagrams that satisfies the three fields of [`Petal.IsFiniteType`](lean/PetalStar.lean). These are known facts about finite type invariants of knots, but they are hypotheses here. The formula for the limit, its density, joint convergence, the corollaries, the bounds for the genus and all results on grids, polygons, links, braids and two-bridge knots are proved only in the paper. The [guide to the proof](lean/README.md) explains the definitions and the hypotheses and lists every correspondence with the paper.

## Reproduce the proofs

Install Git, [elan](https://github.com/leanprover/elan) and Python 3.11 or later. Extract the ZIP into an empty directory and run

```sh
sh verify.sh
```

The script checks the hashes, lets Lake fetch the pinned Mathlib and its compiled files, which needs network access and several gigabytes, and runs the [verifier](verify_lean.py). The verifier compiles the 16 modules in a new temporary directory with warnings as errors, prints the axioms of every theorem and replays every module with LeanChecker. It permits only `propext`, `Classical.choice` and `Quot.sound`, and it trusts the compiled Mathlib that Lake supplies. The [reference log](lean/verification.log) records its output with the hash of each module.

[Lean 4.33.1](https://github.com/leanprover/lean4/commit/819816b2e0a3bf405af45ae5c7af2491d8f5bee6) and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474) are pinned.

## Programs

The programs in [checks](checks/) test single steps of the proofs and the numbers in the paper. They need Python 3.9 or later with NumPy and SciPy, and two of them a C compiler. They support the formulas and do not replace a check of the proofs. In the folder `checks`, for example,

```sh
python3 -B moments.py | diff - moments.txt
```

prints nothing if the output agrees. `links.py`, `alexander_degree.py` and `petal_average.c` take several minutes. The first lines of each file say what it tests and how to run it.

## Credit and licensing

Use [CITATION.cff](CITATION.cff) for this version. The [Apache License 2.0](LICENSE) covers the software. The paper is distributed separately. See [NOTICE](NOTICE).

Mohan Kolli directed the work. Anthropic's Claude generated the proofs and programs, and OpenAI Codex contributed to the verification scripts. No human specialist has reviewed them.
