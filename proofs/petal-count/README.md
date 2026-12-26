# The number of cancellable petal permutations

Lean 4 formalization and programs · [Mohan Kolli](https://orcid.org/0009-0008-0270-2045) · Version 1.0.0 · 2026-12-26 · [doi:10.5281/zenodo.25658572](https://doi.org/10.5281/zenodo.25658572)

This archive accompanies the paper of the same title. A petal diagram describes a knot by a permutation of $N=2n+1$ heights. The permutation is cancellable if it reduces to one entry by repeatedly deleting two cyclic neighbours with cyclically neighbouring heights. The knot is then trivial. Even-Zohar, Hass, Linial and Nowik [asked in 2018](https://2018.permutationpatterns.com/slides/Even-Zohar.pdf#page=34) for the number $F_N$ of cancellable permutations.

## What Lean proves

| Paper | Declaration |
| --- | --- |
| Theorem 1, the exact recurrence for odd $N\ge3$, and the values $F_1,F_3,\ldots,F_{13}$ | [`PetalRecurrence.cycliccount`](lean/PetalRecurrence.lean), [`PetalValues.values`](lean/PetalValues.lean) |
| Theorem 2: $(F_{2n+1}/n!)^{1/n}\to27$ and $F_N\le N\,4^nn!\binom{3n}n\le N\,27^nn!$ for every $n$ | [`PetalGrowth.growth`](lean/PetalGrowth.lean), [`Theorem26.bounds`](lean/Theorem26.lean) |
| Theorem 3 as a limit: $\log\bigl(F_{2n+1}/(27^nn!)\bigr)/n^{1/3}\to3(3/16)^{1/3}a\approx-4.0147$, where $a\approx-2.3381$ is the largest zero of the solutions of Airy's equation that are positive and bounded to the right of it | [`Stretched.stretched_exponential`](lean/StretchAiry.lean) |
| Theorem 4, explicit lower and upper bounds for every $n$ | [`Stretched.count`](lean/StretchMain.lean) |
| Corollary 5, first inequality: the star polygon of a random permutation is unknotted with probability at least $F_N/N!$ | [`Theorem26.cancel`](lean/Theorem26.lean) |

These theorems have no unproved hypotheses. The number in the name `Theorem26` comes from an earlier draft.

**Not proved here.** The paper proves the error term $O(\log n)$ in the exponent, an asymptotic formula for a related count, and the step from the petal diagram to its star polygon. Lean has none of these. Mathlib has no Airy function. The project works with a solution of $A''=xA$ that vanishes at $a$ and is positive and bounded to the right of $a$, and it proves that $a$ does not depend on the solution. That the classical function $\mathrm{Ai}$ is such a solution is a textbook fact outside Lean. The [guide to the proof](lean/README.md) explains the definitions and the route.

## Reproduce the proofs

Install Git, [elan](https://github.com/leanprover/elan) and Python 3.11 or later. Extract the ZIP into an empty directory and run

```sh
sh verify.sh
```

The script checks the hashes and lets Lake fetch the pinned Mathlib and its compiled files, which needs network access and several gigabytes. Then it runs the [verifier](lean/verify.py). The verifier compiles the 71 modules in a new temporary directory, stops at any warning, replays them with Lean's kernel checker, prints the axioms of every declaration in the source and runs Mathlib's linters. It permits only `propext`, `Classical.choice` and `Quot.sound`, and it trusts the compiled Mathlib that Lake supplies. The [recorded logs](lean/verification/) show its output. A new run replaces these logs, so the hashes no longer match afterwards. Extract the ZIP again before a second run.

[Lean 4.37.1](https://github.com/leanprover/lean4/tree/v4.37.1) and [Mathlib 58f6e1a](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) are pinned.

## Programs

The five programs in [checks](checks/) test single steps of the proofs and the numbers in the paper. The proofs do not use them. They need Python 3.11 or later with mpmath, SymPy, NumPy and SciPy. In this folder, for example,

```sh
python3 -IB checks/check_numbers.py | diff - checks/check_numbers.txt
```

prints nothing if the output agrees. Together they take about two minutes. The first lines of each file say what it tests.

## Credit and licensing

Use [CITATION.cff](CITATION.cff) for this version. The [Apache License 2.0](LICENSE) covers the software. The paper is distributed separately. See [NOTICE](NOTICE).

Mohan Kolli directed the work. OpenAI Codex and Anthropic's Claude generated the proofs and programs. No human specialist has reviewed them.
