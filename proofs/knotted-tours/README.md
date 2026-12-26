# Local limits for the Casson invariant and knotting in spatial complete graphs

Lean 4 formalization and programs · [Mohan Kolli](https://orcid.org/0009-0008-0270-2045) · Version 1.0.0 · 2026-12-26 · [doi:10.5281/zenodo.25661223](https://doi.org/10.5281/zenodo.25661223)

This archive accompanies the paper of the same title. Join $n$ points in space pairwise by arcs that meet only at their ends. A Hamiltonian cycle visits every point once and is a knot. The paper bounds the probability that a uniformly random Hamiltonian cycle has a given knot type, or a given second Conway coefficient $a_2$ (the Casson invariant), for every such embedding of the complete graph.

**The main theorems of the paper are proved on paper.** Lean proves parts of the argument, and several of its theorems have hypotheses that only the paper supplies. No Conway or Jones polynomial is defined in Lean.

## What Lean proves

The four folders are separate Lean projects with 320 modules and 2,617 declarations. Six of the modules, with 88 declarations, occur in two projects. Theorem numbers are those of the first version of the paper.

| Paper | Declaration | Hypotheses and gaps |
| --- | --- | --- |
| Theorem 1 for straight edges: every value of $a_2$ has probability at most $C/n^2$, and some value has probability at least $c/n^2$ | [`StraightConway.straight_headline`](spatial-lean/StraightConway.lean) | One hypothesis, a cited theorem: $a_2$ is a knot invariant given by the formula of Polyak and Viro |
| Corollary 7 for straight edges: at most a fraction $C(1+s^2)/n^2$ of the cycles have crossing number at most $s$ | [`StraightConway.straight_crossing`](spatial-lean/StraightConway.lean) | The same hypothesis, and $\lvert a_2\rvert\le\mathrm{cr}^2$ |
| Theorem 1, upper bound for polygonal edges | [`StraightConway.any_frame`](spatial-lean/StraightConway.lean) | None, but the theorem concerns the signed sum over pairs of crossings in a projection. The step to $a_2$ is on paper |
| Theorem 25, linking numbers modulo two of the triangles: the rank is at least $(n-8)/12$ | [`LinkParity.spatial_rank_bound`](spatial-lean/LinkParityDraw.lean) | None. The edges are polygonal, and the linking numbers count overcrossings |
| Corollary 26, infinite rank for random points | [`PlaneNull.PlanesNull.infinite_rank`](spatial-lean/PlaneNullKernel.lean) | None. Linking numbers are signed counts of overcrossings |
| Proposition 42, polynomials in random signs | [`SignWalsh.sign_point`](spatial-lean/SignPoint.lean), [`SignWalsh.sign_interval`](spatial-lean/SignInterval.lean) | None |
| Theorem 3, local limit | [`LatticeLimit.quadratic_law`](spatial-lean/LatticeResult.lean) | Weak convergence, Fourier decay, moment bounds and lower bounds for short intervals |
| Theorem 34, Fourier decay | [`FourWalk.all_tours_large`](decay-lean/FourLarge.lean), [`Adjacency.limit_estimate`](decay-lean/WindowsLimit.lean), [`Adjacency.petal_limit`](decay-lean/WindowsLimit.lean) | The characteristic function is an average of certain expansions outside rare exceptional events, or a limit of such averages. For petal diagrams two such representations are needed |
| Proposition 41, estimating the two diagram densities | [`DensityEstimate.density_rate`](estimator-lean/EstimatorFinal.lean) | Variance identities, block replacements and Fourier decay |
| Section 15, a bound for each Jones polynomial | [`JonesBounds.prescribed_of_scores`](jones-lean/JonesSearch.lean) | A finite encoding of the random cycle, a table of scores and several identities. The paper supplies them |

**Not proved in Lean.** Theorems 2, 4 and 6, the petal and grid cases of Theorem 1 and the explicit bounds in the abstract are proved only in the paper. These are the bound $94.34/\sqrt n$, the share of one half from 35,312 vertices on, the bounds for the Arf invariant and the lower bound for the variance. The count of cancellable petal permutations has [its own archive](https://doi.org/10.5281/zenodo.25658572).

Each project has a guide that explains its definitions: [tours, ranks and lattice limits](spatial-lean/README.md), [Fourier decay](decay-lean/README.md), [density estimation](estimator-lean/README.md) and [the Jones bound](jones-lean/README.md).

## Reproduce the proofs

Install Git, [elan](https://github.com/leanprover/elan) and Python 3.11 or later. Extract the ZIP into an empty directory and run

```sh
sh verify.sh
```

The script checks the hashes and lets Lake fetch the pinned Mathlib and its compiled files, which needs network access and several gigabytes. Then it runs the verifier `verify.py` of each project. Each verifier compiles its modules in a new temporary directory, stops at any warning, replays them with Lean's kernel, prints the axioms of every declaration in the source and runs Mathlib's linters. It permits only `propext`, `Classical.choice` and `Quot.sound`, and it trusts the compiled Mathlib that Lake supplies. The recorded logs are in the folders `verification`. A new run replaces these logs, so the hashes no longer match afterwards. Extract the ZIP again before a second run.

[Lean 4.37.1](https://github.com/leanprover/lean4/tree/v4.37.1) and [Mathlib 58f6e1a](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) are pinned.

## Programs

The four programs in [checks](checks/) test single identities on finite examples and the numerical thresholds of the paper. The proofs do not use them. They need only Python 3.11 or later.

```sh
python3 -IB checks/replay.py
```

runs them and compares their output with the recorded output. The first lines of each file say what it tests.

## Credit and licensing

Use [CITATION.cff](CITATION.cff) for this version. The [Apache License 2.0](LICENSE) covers the software. The paper is distributed separately. See [NOTICE](NOTICE).

Mohan Kolli directed the work. OpenAI Codex and Anthropic's Claude generated the proofs and programs. No human specialist has reviewed them.
