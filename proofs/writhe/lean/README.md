# Random two-component two-bridge links · verification map

[Kernel and axiom log](verification.log) · [Lint log](lint.log) · [Finite tests](../checks/)

**State on 22 December 2026, checked again on 25 December.** The limit laws of the paper, the second moments and the combinatorial statements behind them are proved below, about links and diagrams as modelled in the next section. Some steps of the paper stay on paper: that the diagrams are alternating (Section 2) and reduced (Lemma 3), and that the means over links are exactly zero (Proposition 8). Lemma 9 is replaced by a different estimate. Claude Opus 5.6 wrote the 17 modules. Lean 4.33.1 and Mathlib `0df444a` compile them. All 289 theorems in the source use only `propext`, `Classical.choice` and `Quot.sound`. The kernel replay passes, and so do [Mathlib’s default linters](lint.log). No specialist has read the statements.

## What the words mean in Lean

| Notion | Definition |
| --- | --- |
| Diagram | [WritheDiagram](WritheDiagram.lean) follows the four strand ends of the disc in Section 2 with their orientations. `crossings` lists all crossings with their signs from the right-hand rule and records which join a component to itself. |
| $M$, $\lambda$ | `selfSum` and `linking` add the signs of the self-crossings and half the other signs. |
| $B$, $W$ | `blackFaces` and `whiteFaces` count the circles after every crossing receives its $A$-smoothing, or the other smoothing. |
| $\sigma$, $\xi$ | `signature` is Traczyk’s expression $s_A-c_+-1$. `average` is half the sum over the two relative orientations. |
| $\mathcal L_c$ | `TwoBridgeLink c` in [WritheLinks](WritheLinks.lean) is, for $c\ge2$, the set of two-component words of length $c-2$ up to Schubert’s condition on $(p,q)$. |
| Probability | `linkProb` counts pairs of a link and a relative orientation. `linkMean` is the mean over these pairs. |

## Results

| Paper | Lean |
| --- | --- |
| Theorem 1 | [`joint_local_limit`](WritheTheorems.lean), uniformly over all $m,x,l$ with the two congruences. `joint_support` shows that no other values occur. [`joint_convergence`](WritheLaw.lean) gives the convergence in law, for every bounded continuous test function. |
| Corollary 2 | [`signature_local_limit`, `linking_local_limit`, `average_local_limit`](WritheCorollaries.lean), `signature_odd` and `linking_zero`. The first is stated for $\xi-\lambda$, which is $\sigma$ by `signature_eq`. |
| Lemma 3 | [`blackFaces_eq`, `whiteFaces_eq`, `faces_eq`](WritheDiagram.lean), as counts of smoothing circles. That the diagram is reduced is not formal. |
| Proposition 4 | [`existsUnique_word`](WritheFraction.lean) for coprime $0<q<p$, `twoBridge_reverse` and `schubert_iff`. |
| Lemma 5 | [`two_mul_average`](WritheDiagram.lean). Also `signature_eq` for $\sigma=\xi-\lambda$ and `linking_flip`. |
| Lemma 6 | [`existsUnique_blocks`](WritheBlocks.lean), `block_selfSum`, `block_imbalance`, `block_linking`, `final_block`, `sum_blocks` and `linking_blocks`. |
| Congruences (1) | [`linking_parity`, `selfSum_parity`](WritheDiagram.lean). |
| Proposition 7 | [`generating_function`](WritheSeries.lean), as an identity of formal power series, with `card_series` and [`card_W`](WritheWords.lean). |
| Proposition 8 | [`means`, `selfSum_variance`, `average_variance`, `linking_variance`, `signature_variance`](WritheVariance.lean) for words, with the error at most $80n/2^n$. [`variances_links`](WritheLaw.lean) for links, with the error at most $3000c^2\,2^{-\lfloor c/2\rfloor}$. That the means over links are exactly zero is not formal. |
| Lemma 9 | Replaced by [`norm_charFun_le` and `tendsto_charFun`](WritheLimit.lean), see below. |
| Equation (7) | [`score_eq`, `score_average`, `predicted_eq`, `predicted_signature`](WritheCorollaries.lean). |
| Theorem 10 | [`score_variance`](WritheVariance.lean) for words, [`score_variance_links`](WritheLaw.lean) with the error at most $10^5c^2\,2^{-\lfloor c/2\rfloor}$, [`score_local_limit`, `score_zero`](WritheCorollaries.lean). The statements for links are about $4M-6\xi$, which is $S$ by `score_eq`. |
| After Theorem 10 | [`predicted_local_limit`](WritheCorollaries.lean) is a local limit for $7\,\mathrm{PWr}/2$ with variance $131c/3$. |

## What is taken from topology

These facts are not formalized. They connect the definitions above with links in space.

- Schubert’s theorem, that $S(p,q)$ and $S(p',q')$ are isotopic exactly under the condition in `Schubert`, and the fact that closing a word gives $S(p,q)$ for `twoBridge`.
- The theorem of Kauffman, Murasugi and Thistlethwaite, that a reduced alternating diagram has the minimal number of crossings.
- Traczyk’s formula for the signature.
- The drawings of Section 2. The rules in `start`, `Disc.twist`, `Disc.crossing`, `Disc.outer`, `TwoComponents`, `Arcs.smooth`, `Arcs.outer` and `Arcs.circles` were read from them by hand. That the diagrams are alternating and reduced is proved only in the paper.
- The flype theorem of Menasco and Thistlethwaite, by which $M$ does not depend on the reduced alternating diagram. Lean proves this only for a word and its reverse.

[`classical_check`](WritheChecks.lean) tests these conventions. The kernel compares `signature` and `linking` with the sums of Shinohara and Tuler, which use only $(p,q)$, for all two-component words of length at most eight and both orientations. The same file has the two-component examples of the paper (the family $R^{N-2}$ only for $N=8$), the Hopf link, the $(2,4)$ torus link and the Whitehead link. The remark on mirror images after the proof of Corollary 2 and the numerical table are outside Lean.

## The proof differs from the paper

The paper follows the poles of the generating function. Lean works with the marked end and the relative orientation, which give six states.

1. A letter permutes the states and multiplies by a number of modulus one. Half the sum of the two letters is therefore a contraction, and the parallelogram law measures its loss.
2. If six steps lose little, the values at all states nearly agree up to the weights of short words. [`energy_six`](WritheWalk.lean) turns this into a relative loss of at least `gap² / 418176`, where the gap is $|e^{2i\mu}-1|+|e^{i(\beta+\gamma)}-1|+|e^{2i\gamma}-1|$. It vanishes only at the four points of $\Gamma$.
3. This gives `norm_charFun_le`, the bound $12\exp(-n\,\mathrm{gap}^2/6000000)$, which plays the role of both estimates in Lemma 9.
4. [WritheLimit](WritheLimit.lean) corrects the constant function to second order in the scale. The corrected function is almost an eigenvector with eigenvalue $1-t^2Q/2$, and `tendsto_charFun` follows.
5. [`uniform_inversion`](WritheLocalLimit.lean) is Fourier inversion with dominated convergence, uniformly in the target. The coordinates $(M-m)/2$, $\xi-x$ and $((\lambda-l)-(\xi-x))/2$ in [WritheTheorems](WritheTheorems.lean) merge the four resonance points into one.
6. [`average_close`](WritheLinks.lean) passes from words to links with an error of $24\cdot2^{-\lfloor c/2\rfloor}$ times the largest value.
7. [WritheMoments](WritheMoments.lean) solves the recursions for the second moments in closed form.

## Related formal work

A search of Mathlib, Tau Ceti, Prove2Me and Palomar on 22 December 2026 returned local limit theorems for sums of independent variables in one dimension, among them `TauCeti.Probability.localLimit_lattice`. It returned no formal limit law for links and no local limit theorem for several statistics of a Markov chain. Prove2Me’s index holds titles only and its live search shows one page, so the search does not establish novelty. Mathlib supplies Lévy’s convergence theorem, the Gaussian integral and the change of variables.

## Independent replay

Run [`verify.sh`](../verify.sh) as the [README](../README.md) says. With Mathlib’s cache in place the check takes about three minutes, and the linters take two.
