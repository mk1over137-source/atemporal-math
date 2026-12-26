# The sharp constant for reducing quantum state discrimination to pairs

Lean 4 formalization and programs · [Mohan Kolli](https://orcid.org/0009-0008-0270-2045) · [Atemporal Research](https://atemporalresearch.org) · Version 1.0.0 · 2026-12-26 · [doi:10.5281/zenodo.25661201](https://doi.org/10.5281/zenodo.25661201)

This archive accompanies the paper of the same title. One of $N$ known mixed quantum states is given with known prior probabilities. Let $E$ be the least error in identifying it, and let $p$ be the sum, over all pairs of states, of the least error in telling the two states of the pair apart, each weighted with its prior probability. [Lee and Lami](https://arxiv.org/abs/2609.28440) proved $E\le4p$ and asked for the best constant for each fixed $N$. The paper proves that it is

$$C_N=\bigl(1+\sqrt{1-2/N}\,\bigr)^2\qquad\text{for every }N\ge2.$$

## What Lean proves

| Paper | Declaration |
| --- | --- |
| Theorem 1, the best constant for every $N\ge2$ | [`isLeast_simplexConst`](lean/PairAll.lean) |
| Theorem 2, the bounds for every $p$ and the largest $E$ for small and for large $p$ | [`optError_bounds`, `isGreatest_errorRegion`](lean/PairRegionAll.lean) |
| Corollary 3, all pairs $(p,E)$ for three states | [`errorRegion_three`](lean/PairRegion.lean) |
| Corollary 4, the best constant in a statement about binary tests | [`isLeast_tournamentConst`](lean/PairTournament.lean) |
| Theorem 5, $E$ and the error of the pretty good measurement are at most $\frac u{1+u}$ with $u=4p(1-\frac p{N-1})$ | [`optError_le_tradeoff`](lean/PairBound.lean), [`prettyGood_le_tradeoff`](lean/PairSupport.lean) |
| Formula of Holevo and Helstrom for two states | [`pairError_eq`](lean/PairHelstrom.lean) |

These theorems have no unproved hypotheses. The [guide to the proof](lean/README.md) lists every correspondence with the paper, explains the definitions and says where the proofs differ.

**Not proved here.** The full characterization of equality in Theorem 5, the fact that the constant $C_N$ is too small for the pretty good measurement if $N\ge3$, and the supremum of $E$ over all $N$ for given $p$ are proved only in the paper. For $N\ge4$ and $p$ between the two ranges in Theorem 2 the supremum of $E$ for given $p$ is not known in general. All matrices are finite.

## Reproduce the proofs

Install Git, [elan](https://github.com/leanprover/elan) and Python 3.11 or later. Extract the ZIP into an empty directory, enter the extracted `pairwise-errors-lean-v1.0.0` directory and run

```sh
sh verify.sh
```

The script checks the hashes and repeats the two exact computations below. Then it lets Lake fetch the pinned Mathlib and its compiled files, which needs network access and several gigabytes, and runs the [verifier](verify_lean.py). The verifier compiles the 39 modules in a new temporary directory with warnings as errors, prints the axioms of every theorem in the source files, checks the axioms of all declarations and replays every module with Lean's kernel checker. It permits only `propext`, `Classical.choice` and `Quot.sound`, and it trusts the compiled Mathlib that Lake supplies. The [recorded logs](lean/verification/) show the output of such runs.

[Lean 4.37.1](https://github.com/leanprover/lean4/tree/v4.37.1) and [Mathlib 58f6e1a](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) are pinned.

## Programs

Two programs in [checks](checks/) belong to the proofs in the paper. They use exact arithmetic and only the standard library of Python.

```sh
python3 -I checks/verify_sharp.py
python3 -I checks/verify.py
```

The first one checks the last step for five or more states with the polynomials in [forms.json](checks/forms.json). The second one checks the certificates for three and four states, [certificate3.json](checks/certificate3.json) and [certificate4.json](checks/certificate4.json). Lean independently proves the nonnegativity of the two quadratic forms for $N\ge5$ and the required majorant inequalities and sum identities for $N=3$ and $N=4$. [export_lean.py](checks/export_lean.py) writes the certificates as Lean files.

The other programs are numerical tests and searches. No proof uses them. They need NumPy, and most of them SciPy. The first lines of each file say what it does, and the file with the ending `.txt` holds the output that we recorded.

## Credit and licensing

Use [CITATION.cff](CITATION.cff) for this version. The [Apache License 2.0](LICENSE) covers the software. The paper is distributed separately. See [NOTICE](NOTICE).

Mohan Kolli directed the work. Anthropic's Claude generated the proofs, the certificates and the programs. No human specialist has reviewed them.
