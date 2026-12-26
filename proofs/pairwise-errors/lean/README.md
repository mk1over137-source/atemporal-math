# The sharp constant for reducing quantum state discrimination to pairs, in Lean

Mohan Kolli (https://orcid.org/0009-0008-0270-2045) · 26 December 2026 · Lean 4.37.1, Mathlib v4.37.1 (58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf)

[Definitions](PairBasic.lean) · [Best constant for every N](PairAll.lean) · [Possible pairs for every N](PairRegionAll.lean) · [One measurement from tests](PairTournament.lean) · [Three states](PairRegion.lean) · [Four states](PairRegionFour.lean) · [Bound u/(1+u)](PairBound.lean) · [Pretty good measurement](PairSupport.lean) · [Complements](PairDual.lean) · [Statements and axioms](verification/audit.log)

## What is proved

The main theorem is `isLeast_simplexConst` in [PairAll](PairAll.lean): for every N ≥ 2 the number (1+√(1−2/N))² is the least C such that the least error of N positive semidefinite complex matrices of any finite size is at most C times the sum of their pair errors.

All matrices are `Matrix d d 𝕜` with a finite index type `d` and 𝕜 the real or the complex numbers. The states are indexed by a finite linearly ordered type `ι` with N elements. The order is used only to list each pair once. Names are in the namespace `PairErrors`. "Normalized" means N ≥ 2, `A i ≥ 0` for all i and total trace 1.

| Paper | Lean | Hypotheses |
|---|---|---|
| Theorem 1 | `isLeast_simplexConst` | N ≥ 2. Complex matrices of every finite size |
| Theorem 1, the inequality | `optError_le_simplexConst_mul` | A i ≥ 0, N ≥ 2, any trace |
| Theorem 1, the inequality for N ≥ 5 | `optError_le_mul_pairSum` | A i ≥ 0, N ≥ 5, any trace |
| Theorem 2, inequalities | `optError_bounds` | A i ≥ 0, total trace 1, N ≥ 3 |
| Theorem 2, largest values | `isGreatest_errorRegion` | N ≥ 3 and p in one of the two ranges. Complex matrices of every finite size |
| Corollary 3 | `errorRegion_three`, `mem_errorRegion_three_iff` | none |
| Corollary 4 | `exists_measurement_of_tournament`, `isLeast_tournamentConst` | N ≥ 2, F i j ≥ 0 and F i j + F j i = 1 for i ≠ j |
| Lemma 12 | `exists_blockForm` | A i ≥ 0, N ≥ 1 |
| Lemma 13 | `two_rtr_le_pairError` | none |
| Proposition 14 | `optError_le_of_cert` | A i ≥ 0, N ≥ 1, C > 0, and a matrix J as in the paper exists for every X ≥ 0 with X i i = 1 |
| Lemma 15 | `certT_posSemidef` | as in the paper |
| Lemma 16 and Proposition 17, in the form that the proof of Theorem 1 uses: J satisfies the hypotheses of Lemma 15 | `exists_certificate`, from `pinching_le`, `pinching_nonneg`, `sum_formG_le` and `sum_formT_le` in the namespace `PairErrors.Spectral` | 0 < s < 1, ν = (1 − s²)/2, Nν = 1, X ≥ 0 with X i i = 1, and the two real forms are nonnegative on [0, 1/ν] |
| Proposition 18 | `formG_nonneg`, `formT_nonneg` | 10/13 < s < 1 and 0 ≤ x ≤ 1/ν, where ν = (1 − s²)/2 |
| Lower bound (2) | `pairSum_le_optError` | A i ≥ 0, N ≥ 1 |
| Lower bound (2) is best possible for every p | `isLeast_errorRegion` | N ≥ 1 and 0 ≤ p ≤ (N−1)/2 |
| Bound (6), random pair | `optError_le_random_pair` | A i ≥ 0 |
| The set of all pairs is convex | `convex_errorRegion` | N ≥ 1 |
| Four states, both ranges | `optError_four_bounds`, `isGreatest_errorRegion_four` | A i ≥ 0 and total trace 1 for the bounds, p in one of the two ranges for the largest values |
| Best constants for three and four states | `isLeast_three`, `isLeast_four` | none |
| Proposition 19 | `HasMajorants.mul_optError_le` with general K and g | A i ≥ 0, N ≥ 1, and for all self-adjoint unitaries X i of size 2d matrices U p with U p ≥ ±(X i − X j) and the sum K + g ∑ X i |
| Proposition 20 | `majorants_three`, `majorants_four` | none. The tests `cert3_ok`, `cert3_sum`, `cert4_ok`, `cert4_sum` are evaluated by the kernel |
| Theorem 5, best measurement | `optError_le_tradeoff`, and `optError_le_div` with 4p/(1+4p) | normalized |
| Theorem 5, least error at most the errors of the two measurements | `optError_le_squareMeas`, `optError_le_prettyGood` | A i ≥ 0, N ≥ 1 |
| Theorem 5, error of the square measurement at most 1 − (tr T)² | `squareMeas_le` | A i ≥ 0, total trace 1 |
| Theorem 5, 1 − (tr T)² | `one_sub_sq_rtr_rootSq_le` | normalized |
| Theorem 5, pretty good measurement | `prettyGood_le_tradeoff` | normalized |
| Proposition 6, upper bound | `optError_le_dualBound`, from `exists_compl` | normalized |
| Proposition 7, 1 − (tr T)² | `one_sub_sq_rtr_rootSq_le_quadBound` | normalized |
| Proposition 7, pretty good measurement | `prettyGood_le_quadBound` | normalized |
| Corollary 8 | `prettyGood_le_simplexConst` | normalized, and the error is at least 1/N |
| 1 − tr T ≤ 1 − (1+4p)^(−1/2) ≤ 2p | `audenaert_mosonyi` | normalized |
| Equiangular tight frames, least error 1 − d/N = u/(1+u) | `optError_frameStates` | N ≥ 2, equally likely unit vectors that form a tight frame with constant absolute inner products |
| Regular simplex, least error C_N p, for every N ≥ 2 | `optError_simplexVec` | none. The vectors are explicit |
| Formula of Holevo and Helstrom | `pairError_eq` | A, B ≥ 0 |

## Definitions

- `rtr Z` is the real part of the trace of `Z`.
- `pairError A B` is the infimum of `rtr (A * (1 - M)) + rtr (B * M)` over 0 ≤ M ≤ 1, and `pairSum A` is the sum over the pairs i < j. `pairError_eq` in [PairHelstrom](PairHelstrom.lean) gives the formula with the trace norm.
- `optError A` is the infimum of `∑ i, rtr (A i * (1 - E i))` over all families `E i ≥ 0` with sum 1. For a nonempty family of positive semidefinite matrices, `exists_optimal` in [PairDuality](PairDuality.lean) shows that this infimum is attained.
- `prettyGood A` and `squareMeas A` use the inverse square root of `∑ i, A i` and the inverse of `rootSq A` on the support, that is, with the value 0 at the eigenvalue 0.
- `rootSq A` is the positive square root of `∑ i, A i * A i`.
- `tradeoff n p` is u/(1+u) with u = 4p(1 − p/n). `simplexConst N` is (1+√(1−2/N))².
- `errorRegion N` is the set of the pairs `(pairSum A, optError A)` for all families of N positive semidefinite complex matrices with total trace 1, of every finite size. `convex_errorRegion` shows that it is convex.
- `regionBound N p` is the smallest of the three upper bounds in Theorem 2.
- `dualBound N p` and `quadBound N p` are the right sides in Propositions 6 and 7.
- `HasMajorants ι d 𝕜 K g` is the hypothesis of Proposition 19 for matrices of size d, with any numbers K and g.
- `IsTournament F` says that F i j ≥ 0 and F i j + F j i = 1 for all i ≠ j, and `IsTournamentConst N C` is the statement of Corollary 4 with the constant C.
- `IsPairConst N C` says that `optError A ≤ C * pairSum A` for every family of N positive semidefinite complex matrices of every finite size.

`audenaert_mosonyi` is Conjecture 3.8 of Audenaert and Mosonyi (2014) with their number Γ* replaced by 1 − tr T. The two are equal by a theorem of Tyson, which is not formalized here. The conjecture also follows from earlier work of Eriksson, see the paper.

## How the proofs differ from the paper

For five or more states Lean follows Section 2 of the paper up to the last step. The proof that the two forms are nonnegative completes the squares in y and z. The remaining forms in v and w have the zeros at x = 0, x = 1 and x = x₀ as explicit factors, and the polynomials are expanded in products t^i (1−t)^j r^k (1−r)^l with nonnegative coefficients. So Lean uses only determinants of size two and no argument by continuity. The certificate is split into independent parts: [PairStates](PairStates.lean) (the block matrix of an optimal measurement), [PairHalf](PairHalf.lean) (one pair), [PairLinear](PairLinear.lean) (the linear problem), [PairLocal](PairLocal.lean) (removing the square roots), [PairSpectral](PairSpectral.lean) (the operator J and the two forms), [PairFormG](PairFormG.lean) and [PairFormT](PairFormT.lean) (positivity). Corollary 4 is proved by separating a point from a closed convex set and not by the minimax theorem.

The paper proves Theorem 5 with a short argument that was found after the Lean proofs were written. The Lean proofs follow an earlier argument with the same statement. It has free parameters that are optimized at the end ([PairSums](PairSums.lean), [PairLyapunov](PairLyapunov.lean), [PairPretty](PairPretty.lean), [PairScalar](PairScalar.lean)), and it treats singular matrices by adding noise and taking a limit. The proofs of Proposition 7 in Lean use one free number instead of the Cauchy–Schwarz inequality. The bound (2) is proved with explicit tests for the pairs.

## The certificates

[PairThreeData](PairThreeData.lean) and [PairFourData](PairFourData.lean) hold integers written by [export_lean.py](../checks/export_lean.py) from the certificates in [checks](../checks/). [PairWords](PairWords.lean) defines polynomials in self-adjoint unitaries and proves that the arithmetic of coefficient trees agrees with matrices. [PairCertificate](PairCertificate.lean) proves that a certificate which passes the test `Cert.ok` gives a positive semidefinite matrix. The tests are evaluated by the kernel (`decide +kernel`). `native_decide` is not used.

## On paper only

The bound of Qiu and Li before (2), the remark on commuting matrices in the introduction, that Corollary 3 is also exact for equally likely states, the inequality D_s ≤ u for equally likely pure states, the consequences for the inequality (10), the case of equality in Proposition 6 and the remark after its proof, the characterization of equality at the upper endpoint after Theorem 5, the comparisons in (7) and (8), the failure of the two bounds for the explicit measurements, the comparison after Proposition 7, the failure of the quadratic-form argument for N = 3, 4 after Proposition 18, the last statement of Proposition 7 (that the bound is attained), the statement on dimension at most N − 1 in Corollary 8 and the remark on the dimension after it, the constant L_N (Proposition 9) and the remarks after its proof, the characterization of equality (Theorem 10) apart from statement (b) for equiangular tight frames, the supremum over all N (Theorem 11), Remark 21 (majorants exist for every N), Remark 22 (the error in excluding a state), Lemma 23, Remark 24, the second example and the discussion of few states in Section 7, and the remarks in Section 8.

## Reproduction

```sh
shasum -a 256 -c verification/SOURCES.sha256
lake exe cache get
lake build
lake env python3 -I -B ../verify_lean.py
```

Run these commands in this folder. `lake build` checks everything. [`verify_lean.py`](../verify_lean.py) compiles all modules again in an empty folder with warnings as errors, checks the axioms of every declaration and replays the modules with the kernel checker. Only `propext`, `Classical.choice` and `Quot.sound` are accepted. The records of 26 December 2026 are in [verification](verification/). They also show a run of Mathlib's linters.

Claude wrote the Lean files. Another AI session compared the statements with the paper. No person has reviewed them.
