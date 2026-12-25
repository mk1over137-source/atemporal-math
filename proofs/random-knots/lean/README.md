# Limit laws for random petal diagrams · verification map

[Kernel and axiom log](verification.log) · [Lint log](lint.log) · [Test of the hypotheses](../checks/lean_facts.txt)

**State on 23 December 2026, checked again on 25 December.** Conjecture 5 of [Even-Zohar, Hass, Linial and Nowik](https://arxiv.org/abs/1411.3308) is proved below for every knot invariant that satisfies the three facts in the next section. The facts are standard for invariants of finite type, but they are hypotheses here and not theorems. Knots, isotopy and finite type invariants themselves are not defined in Lean. Claude Opus 5.6 wrote the 16 modules. Lean 4.33.1 and Mathlib `0df444a` compile them. All 198 theorems in the source, private ones included, use only `propext`, `Classical.choice` and `Quot.sound`. The kernel replay passes, and so do [Mathlib’s default linters](lint.log). No specialist has read the statements.

## The theorem

[`petal_limit_law`](PetalTheorem.lean) says the following. Let `V` satisfy `IsFiniteType m V`. Then there is a probability measure $\mu$ on $\mathbb R$ such that, as $n\to\infty$,

- the mean of $f(V/n^m)$ over all petal diagrams with $2n+1$ petals tends to $\int f\,d\mu$ for every bounded continuous $f$,
- $\mu$ has all moments, and the mean of $(V/n^m)^k$ tends to $\int x^k\,d\mu$ for every $k$.

## What the words mean in Lean

| Notion | Definition |
| --- | --- |
| Star diagram | For odd $N$ the closed polygon with $N$ straight strands that joins the tips of the petals, as in Figure 4 of [Even-Zohar et al.](https://arxiv.org/abs/1411.3308) The strands are numbered in the order of travel. Two strands cross once, unless they are cyclic neighbours. |
| Crossing choice | `Choice N` in [PetalStar](PetalStar.lean) has one bit for each pair of strands. It says whether the earlier strand is the upper one at their crossing. All combinations are allowed, since the crossings are different points. The bits of cyclic neighbours, including the first and the last strand, are ignored. |
| Petal diagram | `ofHeights h` is the choice given by the heights `h` of the strands. The star diagram with this choice is the knot of the petal diagram with these heights. `petal π` in [PetalPermutation](PetalPermutation.lean) takes the values of a permutation as heights. |
| Random petal diagram | `mean n f` in [PetalTheorem](PetalTheorem.lean) is the sum of `f (petal π)` over all permutations of the $2n+1$ strands, divided by $(2n+1)!$. |
| Invariant | A family `V n` of real functions on `Choice (2 * n + 1)`. The number `V n c` stands for the value of the invariant on the star diagram with $2n+1$ strands and the choice `c`. For $n=0$ this is the trivial knot. |
| Loop | The strands $2k+1$ and $2k+2$, for $k=0,\dots,n-1$. |
| $\Phi$ | [`mobius`](PetalMobius.lean) is the alternating sum over the subsets of a set of loops, and [`loopSum`](PetalKernel.lean) applies it to the invariant. |

## What is taken from topology

The structure `IsFiniteType m V` in [PetalStar](PetalStar.lean) has three fields. A reader has to accept them for the invariant in question.

1. `alternating`. The alternating sum of the values over the changes of any $m+1$ bits is zero. If one of these bits is ignored, the terms cancel in pairs. Otherwise the bits belong to $m+1$ different crossings. Up to a sign the sum is then the value on a singular knot with $m+1$ double points, and it is zero by the definition of order at most $m$.
2. `rotate`. If the top strand of a petal diagram is moved to the bottom, the value does not change. The strand can be moved over or under all others to the outside of the petals, and the two results are the same knot. [Adams et al.](https://arxiv.org/abs/1311.0526) state this after their Definition 2.
3. `remove`. If two consecutive strands have neighbouring heights, both can be removed without a change of the value. This is Corollary 5 of [Colton, Glover, Hughes and Sandberg](https://arxiv.org/abs/1812.08930). It is stated there for the heights $0,\dots,2n$ and for words up to cyclic permutation, so it does not matter which strand comes first. Only the order of the heights matters.

The second and the third field are required for choices that come from distinct heights only.

[`lean_facts.py`](../checks/lean_facts.py) tests the three fields for the Casson invariant, which has order two and is far from constant on these diagrams. There was no failure in 4500 random tests of the first with real crossings, 300 tests with an ignored bit and 2000 tests of each of the other two. So the hypotheses do not hold only for trivial families.

Without the first field the theorem is false. The square of the Casson invariant satisfies the other two and has order four, and divided by $n^2$ it does not converge. Without the third it is false too, since $V=n^{m+1}$ for all choices satisfies the first two. We do not know whether the second is needed.

## Results

| Paper | Lean |
| --- | --- |
| Theorem 1(a) for petals and one invariant | [`petal_limit_law`](PetalTheorem.lean). Joint convergence of several invariants is not stated. |
| Theorem 1(b) and (c) | Not formal. The theorem gives the existence of the limit, not its formula or its density. |
| Equation (8) | [`sum_mobius`, `mobius_insert`](PetalMobius.lean), [`total_loopSum`](PetalPermutation.lean) |
| Lemma 6, vanishing for more than $2m$ loops | [`IsFiniteType.mobius_value_eq_zero`](PetalSwap.lean). The formula with linking numbers for exactly $2m$ loops is not formal. |
| Lemma 7 | [`mobius_reverse`](PetalMobius.lean) for one place, [`IsFiniteType.sum_mobius_swap`](PetalSwap.lean) for several places |
| Section 3, petals: strand 0 is lowest and the other heights are independent and uniform | [`IsFiniteType.sum_petal`, `sum_pattern`, `IsFiniteType.mean_petal`](PetalPermutation.lean) |
| Proposition 8 | [`IsFiniteType.mean_eq`, `IsFiniteType.moment_eq`](PetalMean.lean) |
| Lemma 9 | Replaced by [`IsKernel.integral_mul_eq_zero`, `IsKernel.integral_sum_sq_le`](PetalSquare.lean) |
| Proposition 10 | Replaced by [`IsOrderKernel.exists_tendsto_total`](PetalLimit.lean), see below |
| $v^k$ has order at most $km$ | [`IsFiniteType.mul`, `IsFiniteType.pow`](PetalMoments.lean) |

Corollary 2 and the results on grids, polygons, links, braids and two-bridge knots are outside Lean.

## The proof differs from the paper

The paper writes the invariant as a sum of ordered sums and applies a limit theorem for martingales and stochastic integrals. Lean avoids stochastic integrals.

1. Exchange the two strands of a loop at random. By Lemma 7 this makes the alternating sums vanish as soon as there are more than $2m$ loops when the exchanged ones count twice ([PetalSwap](PetalSwap.lean)).
2. So $\Phi(S)$ and $\Phi(S')$ are orthogonal unless $|S\cup S'|\le2m$, and the second moment of the sum of all $\Phi(S)$ is at most a constant times $n^{2m}$ ([PetalSquare](PetalSquare.lean)).
3. Round the heights to $L+1$ values. A single $\Phi(S)$ with at most $2m$ loops changes only if two of its at most $4m$ heights are rounded to the same number, which has probability at most a constant over $L$ ([PetalRound](PetalRound.lean)).
4. Cut the loops into $M$ blocks. Sets with two loops in one block are rare. They contribute at most a constant over $M$, and the loops left over by the blocks at most a constant times $M/n$ ([PetalBlock](PetalBlock.lean)).
5. What is left depends only on the number of loops in each block with given rounded heights. By step 1 it is $n^m$ times a polynomial in the centred counts divided by the square root of the block length ([PetalCount](PetalCount.lean), [PetalCentre](PetalCentre.lean)).
6. The counts satisfy a central limit theorem for random vectors, which follows from the one in Mathlib for real variables and Lévy’s theorem ([PetalClt](PetalClt.lean), [PetalSpread](PetalSpread.lean)). So the polynomial converges in law.
7. The error in steps 3 and 4 is small in mean square, uniformly in $n$. Hence the characteristic functions converge ([PetalLimit](PetalLimit.lean)).
8. The powers of the invariant are of finite type too, so all moments are bounded and converge ([PetalMoments](PetalMoments.lean)).

## Related formal work

A search of Mathlib, Tau Ceti, Prove2Me and Palomar on 23 December 2026 found no matching limit theorem and no proved theorem on finite type invariants or random knots. Prove2Me lists a question on the dimension of a space of finite type invariants, which is not a proof. The statements were read but not compiled. Prove2Me’s live search shows one page, so the search does not establish novelty. The general tools of the proof are not new.

- *Central limit theorem for random vectors.* A newer Mathlib has `ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_sum_sub`, and Tau Ceti has `TauCeti.tendstoInDistribution_sum_of_lindeberg`. The Mathlib commit used here has only the theorem for real variables. [`exists_tendstoInDistribution`](PetalClt.lean) derives the vector form from it, without naming the Gaussian limit. It can be dropped after an update of Mathlib.
- *Convergence of moments.* Tau Ceti has `TauCeti.tendsto_integral_of_rpow_bound`, which is more general than [`tendsto_integral_of_sq_le`](PetalMoments.lean).
- *Sums over sets of loops.* Tau Ceti has a limit theorem for U-statistics at the scale $\sqrt n$, where a degenerate kernel such as ours gives the limit zero. A Prove2Me entry with multiple Wiener integrals as limits treats one special model and is listed as open.

Mathlib supplies Lévy’s convergence theorem, Slutsky’s theorem and the infinite product of the uniform law.

## Independent replay

Run [`verify.sh`](../verify.sh) as the [README](../README.md) says. With Mathlib’s cache in place the check takes about three minutes, and the linters take two.
