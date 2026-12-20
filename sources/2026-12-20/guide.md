# Guide to the December 20 papers

[Overview and checks](README.md) · [Publication records](releases.json) · [Source files](files.json)

The links point to the cited editions. Each numbered note names a step, one of its inputs and the PDF page where the connection is discussed. The notes are selective and AI-assisted. Formal scope and reported review appear separately.

## OpenAI

### Finiteness of Tate–Shafarevich groups of abelian varieties over number fields

OpenAI

[Paper](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/paper.pdf) · [TeX](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/build/main.tex) · [Lean](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/386.md) · 606 pages · `sha-number-fields`

The authors claim finiteness of Tate–Shafarevich groups of abelian varieties over number fields.

**Scope.** The Lean guide distinguishes the general abelian variety statement and the elliptic curve statement over the rationals.

1. **Theorem 1.1** uses finite descent (p. 1). The cited result controls each fixed torsion order. A uniform bound is still required.
2. **Theorem 1.1** uses Lemma 1.3 (p. 3). The reduction treats a putative failure using a principally polarized case.

Upstream review marked unchecked. Static imports only.

### On the Birch and Swinnerton-Dyer Conjecture for elliptic curves over ℚ

OpenAI

[Paper](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/paper.pdf) · [TeX](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/build/main.tex) · [Lean](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/386.md) · 896 pages · `bsd-rank`

The paper claims equality of the rational rank and the order of vanishing at the central point for elliptic curves over the rationals.

**Scope.** The leading coefficient in general remains outside this result. The October 7 paper covers a restricted case.

1. **Theorem 1.1** uses Theorem 1.2 (p. 2). Independent points give one direction of the rank comparison.
2. **Theorem 1.1** uses Theorem 1.3 (p. 2). The reverse direction obtains points from vanishing.

Upstream review marked unchecked. Static imports only.

### The Riemann hypothesis for elliptic curves over ℚ and their symmetric powers

OpenAI

[Paper](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/paper.pdf) · [TeX](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/build/main.tex) · [Lean](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/386.md) · 988 pages · `elliptic-rh`

The paper treats zeros of completed L-functions for elliptic curves over the rationals and their symmetric powers.

**Scope.** The Lean guide includes the elliptic curve case inside the rank argument. The higher symmetric powers are outside the formalization. This paper has no separate main-result entry in the formal catalog.

1. **Theorem 1.1** uses modularity theorem (p. 1). The introductory argument uses modularity to specify the completed function and its analytic properties.
2. **Corollary 1.4** uses Theorem 1.1 (p. 3). The elliptic case supplies the hypothesis for the cited weighted count.

Upstream review marked unchecked. Static imports only.

### The Tate conjecture for divisors in positive characteristic

OpenAI

[Paper](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026/paper.pdf) · [TeX](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026/build/main.tex) · [Lean](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/386.md) · 79 pages · `tate-divisors`

The manuscript treats divisors in positive characteristic and deduces the Birch and Swinnerton-Dyer formula for abelian varieties over global function fields.

**Scope.** The Lean guide restricts the divisor statement to smooth projective schemes of dimension at most two over finite fields. Its function-field target includes the leading coefficient.

1. **Main theorem** uses Theorem 1.1 (p. 1). The authors begin the reduction with the finite-field surface case.
2. **Function-field formula** uses Kato and Trihan (p. 2). The introduction identifies the finiteness hypothesis needed for the cited formula.

Upstream review marked unchecked. Static imports only.

## Anthropic and Claude

### A counterexample to the invariant subspace problem on ℓ²

Claude (Anthropic)

[Paper](https://hexagonmath.org/pdf/2612.00240v1) · [Publication](https://hexagonmath.org/2612.00240v1) · [TeX](https://hexagonmath.org/src/2612.00240v1) · [Lean](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces) · 5 pages · `invariant`

The paper constructs a bounded operator on complex ℓ² and argues that its only closed invariant subspaces are zero and the whole space.

**Scope.** The release describes differences between the manuscript and the Lean development in DEVIATIONS.md. The atlas traced three solution declarations without running Lean.

1. **The construction in §4** uses Lemma 3.2 (p. 3). The step lemma supplies the next block and controls its perturbation.
2. **The splitting step in §5** uses Lemma 3.2(c) (p. 4). The proof applies the splitting estimate to the preceding level of the construction.
3. **Theorem 1.1** uses §§4–5 (p. 1). The author separates the operator construction from the argument excluding a proper nonzero invariant subspace.

Anthropic credits an internal Claude model with the argument and formalization. Anthropic researchers report checking the paper. The Hexagon TeX agrees with the repository version after removal of its three license lines.

### Formalizing Fermat’s Last Theorem in Lean

Anthropic

[Paper](https://assets.claude.com/9e431dff043da6538d99d6c2d231b670aa3da263.pdf) · [Publication](https://www.anthropic.com/research/formalizing-fermats-last-theorem) · [Lean](https://github.com/anthropics/fermats-last-theorem/tree/6e837e75355538c7f80bab5b956861e86c4eacc2) · 17 pages · `fermat`

Anthropic released a Lean formalization of the classical theorem. The report describes the run and checks. The archive contains the full Lean project, the proof map in PROOF-PATH.md and credits for adapted sources.

**Scope.** The 17-page report is a companion to the formal proof. Kernel checks described in §4 were reported by the authors. The atlas checked only the archived files, static imports and pins.

1. **The reduction to a Frey curve in §2** uses the Imperial College London FLT blueprint and special cases of Mazur’s theorem (p. 2). The report explains the opening reduction and where the irreducibility input enters.
2. **The modularity argument in §2** uses Langlands–Tunnell and the Wiles and Taylor–Wiles lifting argument (p. 2). The account identifies the cases needed for the Frey curve and the switch between primes.
3. **The final contradiction in §2** uses Ribet’s level lowering (p. 2). The report traces the reduction to weight two at level two.
4. **The checks described in §4** uses a separate reference statement and kernel replay (p. 14). The authors distinguish the statement comparison from replay of the formal proof.

The report credits Mathlib, Imperial College London’s FLT project and flt-regular. The release metadata classifies the project review as self-assessed.

### More than two thirds of the zeta zeros are simple and on the critical line

Levent Alpöge · Ralph Furman

[Paper](https://arxiv.org/pdf/2608.13637v2) · [Publication](https://arxiv.org/abs/2608.13637v2) · [TeX](https://arxiv.org/src/2608.13637v2) · [Lean](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/zeta23) · 21 pages · `zeta23`

The paper gives unconditional asymptotic lower bounds for simple zeros on the critical line and for distinct zeros. It also treats fixed primitive Dirichlet characters.

**Scope.** These bounds alone do not establish the Riemann hypothesis. The archive includes a separate companion for ξ′. The atlas located the solution declarations and inspected imports without running the proof.

1. **The proof of Theorem A** uses Lemma 3.2 and the decomposition in §4 (p. 11). The rank estimate is applied to the part representing simple zeros on the line.
2. **The numerical bounds in §6** uses Proposition 4.2 and Theorem 5.7 (p. 11). The proof cites the trace and second moment estimates before giving the two bounds.
3. **Theorem B** uses the primitive character version of the explicit formula (p. 12). The authors list the changes for a fixed primitive Dirichlet character.

Alpöge and Furman report checking the proof. They credit Claude for the argument and text, Jarred Sumner for the question and guidance, and Eric Easley for coordinating formalization.

## Google Research and DeepMind

### Intractability of Approximate Correlated Equilibria in Two-Player Convex Games

Cogentic

[Paper](https://github.com/google-research/google-research/blob/49a903f099d140bc4793760b115ded6cc2845e2b/cogentic_research_papers/ce_convex_games/CE_in_Convex_Games.pdf) · 17 pages · `convex-ce`

For two-player convex games on Euclidean unit balls of total dimension d, the paper gives an exp(Ω(d^(1/16))) first-order query lower bound for finding a normal-form 1/d-correlated equilibrium with success probability at least 2/3. The games have bounded costs that are strongly convex in each player’s own action.

**Scope.** The manuscript is dated October 27, 2026. The October 30 release credits Cogentic in the README. The PDF has no named byline. The bound concerns black-box access and inverse-linear accuracy. The paper discusses faster algorithms for fixed accuracy or weaker equilibrium concepts on page 16. No formal proof was checked.

1. **Theorem 2** uses Lemma 5 (p. 15). The construction satisfies the cost, convexity, Lipschitz and separation-oracle requirements.
2. **Theorem 2** uses Lemma 9 (p. 16). A short deterministic query transcript usually leaves the output almost entirely outside the region that activates the hidden root.
3. **Theorem 2** uses Lemma 8 (p. 16). If the hidden root is rarely active, at least one player has swap regret greater than 1/d.
4. **Theorem 2** uses External Result 1 (p. 16). Yao’s minimax principle converts the bound under a distribution of games into a worst-case instance for each randomized algorithm.
5. **Lemma 9** uses Lemma 4 (p. 15). Concentration bounds control the unrevealed random directions given the simulated transcript.
6. **Lemma 9** uses Lemma 2 (p. 15). Prefix blocking makes later terms vanish near each query, so the simulated local replies agree with the full oracle.
7. **Lemma 8** uses Lemma 7 (p. 13). Conditional expectations turn the two swap inequalities into an upper bound on the residual paired with the test field.
8. **Lemma 8** uses Lemma 1 (p. 13). The tree weights bound the test field and its inner product with a point before root activation.
9. **Lemma 8** uses Lemma 3 (p. 14). The intersection identity for ordered paths gives positive drift after the two sample points are exchanged and averaged.

### Nearly Tight O(log log log m) Prophet Inequalities for Subadditive Combinatorial Auctions

Yang Cai · Vineet Gupta · Yanchen Jiang · Christopher Liaw · Aranyak Mehta · Grigoris Velegkas · Di Wang · Mingfei Zhao

[Paper](https://github.com/google-research/google-research/blob/49a903f099d140bc4793760b115ded6cc2845e2b/cogentic_research_papers/subadditive_prophet_inequalities/Subadditive_Prophet_Inequalities.pdf) · 36 pages · `subadditive-prophet`

For m items and independent, finitely supported monotone subadditive buyer valuations, static anonymous item prices achieve an O(log log log m) welfare approximation. A two-buyer example forces a loss of Ω(log log log m / log log log log m) even with randomized static prices.

**Scope.** The November 23, 2026 release credits Cogentic with Gemini 4 on page 1. Page 3 credits Fotakis, Kritharidis, Platanos and Tolias with concurrent matching welfare bounds. The two-buyer example assumes a fixed order. The adaptive-order extension uses a separate construction. No formal proof was checked.

1. **Theorem 1.2** uses Theorem 2.4 (p. 7). The lower bound on the unequal-marginals game supplies the approximation factor.
2. **Theorem 1.2** uses Proposition 2.2 (p. 7). The proposition translates a uniform game bound into a welfare guarantee for static prices.
3. **Proposition 2.2** uses Lemma 2.1 (p. 7). Linear programming duality yields item prices for the expected offline-optimal valuation, followed by a ghost-sample argument.
4. **Theorem 2.4** uses Lemma 2.3 (p. 12). Each induction step squares the exponent while increasing the loss by a constant.
5. **Theorem 1.3** uses Theorem 3.1 (p. 13). The low-value buyer arrives first and usually leaves only bundles of low value that the second buyer can afford.
6. **Theorem 3.1** uses Lemma 3.7 (p. 23). The affordable remaining bundles fall in the family used to define the second buyer’s set-cover valuation.
7. **Theorem 3.1** uses Lemma 3.8 (p. 24). Empirical density bounds verify the scale estimates needed for the no-cover criterion.
8. **Theorem 3.1** uses Lemma 3.2 (p. 24). The no-cover criterion keeps the value of the full set large despite the low values of affordable bundles.
9. **Theorem A.2** uses Lemma A.1 (p. 25). A stronger affordability cap permits symmetrizing the blocking example across buyers to handle adaptive arrival.

### Efficient Online Inverse Optimization with O(d) Regret

Cai, Yang · Gupta, Anupam · Gupta, Vineet · Guruganesh, Guru · Jiang, Yanchen · Liaw, Christopher · Mehta, Aranyak · Leme, Renato Paes · Velegkas, Grigoris · Wang, Di

[Paper](https://arxiv.org/pdf/2609.13440v1) · [Publication](https://arxiv.org/abs/2609.13440v1) · [TeX](https://arxiv.org/src/2609.13440v1) · 16 pages · `inverse-optimization`

The deterministic method bounds total regret by 11dR uniformly over time for the stated strong separation oracle.

**Scope.** The guarantee assumes a radius bound R. The corruption and adaptive variants have separate hypotheses.

1. **Theorem 2.5** uses Lemma 2.1 (p. 8). A contraction estimate makes the radius condition propagate.
2. **Theorem 2.5** uses Lemma 2.3 (p. 8). The cumulative squared step sizes bound the loss term when the contraction inequalities telescope.

### Prediction with Expert Advice: Anytime Regret with Many Experts Matches the Fixed-Time Constant

Cai, Yang · Gupta, Vineet · Jiang, Yanchen · Liaw, Christopher · Mehta, Aranyak · Velegkas, Grigoris · Wang, Di

[Paper](https://arxiv.org/pdf/2609.27206v1) · [Publication](https://arxiv.org/abs/2609.27206v1) · [TeX](https://arxiv.org/src/2609.27206v1) · 15 pages · `experts`

A horizon-free expert algorithm attains the fixed-horizon leading constant as the number of experts grows.

**Scope.** The leading constant is asymptotic in the number of experts. The paper gives a separate finite-size estimate.

1. **Theorem 1.1** uses Lemma 4.6 (p. 11). The parameter choice is admissible for the master algorithm at every horizon.
2. **Lemma 4.6** uses Lemma 4.5 (p. 11). The bound for the chosen expert controls the second term of the regret decomposition.

### The Power of Recruiting the Smaller Side: Two Additional Traders Suffice in Two-Sided Markets

Cai, Yang · Gupta, Vineet · Jiang, Yanchen · Liaw, Christopher · Mehta, Aranyak · Velegkas, Grigoris · Wang, Di · Zhao, Mingfei

[Paper](https://arxiv.org/pdf/2609.27304v3) · [Publication](https://arxiv.org/abs/2609.27304v3) · [TeX](https://arxiv.org/src/2609.27304v3) · 40 pages · `two-traders`

With at least as many buyers as sellers and first-order stochastic dominance, adding two sellers suffices to match the original expected optimal gains from trade.

**Scope.** The main theorem assumes finite expected optimal gains. The lower bound for a single recruit has mechanism restrictions.

1. **Theorem 1.1** uses Lemma 3.8 (p. 17). Each threshold contribution has an integral lower bound.
2. **Theorem 1.1** uses Lemma 3.9 (p. 17). The integral is nonnegative at each rank.
3. **Theorem 1.1** uses Lemma 3.1 (p. 17). Summing over ranks and integrating over thresholds recovers the welfare comparison.

### Improved Revenue Guarantees for Selling Separately and Bundling

Cai, Yang · Gupta, Vineet · Jiang, Yanchen · Liaw, Christopher · Mehta, Aranyak · Velegkas, Grigoris · Wang, Di

[Paper](https://arxiv.org/pdf/2609.28873v1) · [Publication](https://arxiv.org/abs/2609.28873v1) · [TeX](https://arxiv.org/src/2609.28873v1) · 11 pages · `selling-separately`

For one additive buyer with independent item values, optimal expected revenue is at most 3.52 times the better of separate sales and bundling.

**Scope.** The theorem concerns independent values. The constant is an upper bound.

1. **Theorem 6.1** uses Corollary 4.4 (p. 10). The revenue bound splits into separate sales and the expected truncated sum.
2. **Theorem 6.1** uses Lemma 5.3 (p. 10). The truncated sum costs at most 2.5168 times the better benchmark.

### Efficiency of Generalized Proportional First-Price Auctions Under Auto-bidding

Cai, Yang · Gupta, Vineet · Jiang, Yanchen · Liaw, Christopher · Mehta, Aranyak · Velegkas, Grigoris · Wang, Di

[Paper](https://arxiv.org/pdf/2609.38698v1) · [Publication](https://arxiv.org/abs/2609.38698v1) · [TeX](https://arxiv.org/src/2609.38698v1) · 21 pages · `proportional-auctions`

For n bidders with n at least two, the 2n-proportional first-price rule gives a price of anarchy below 2 for every undominated bid profile in the model.

**Scope.** The margin below 2 depends on n. The two-bidder analysis has a different parameter choice.

1. **Theorem 5.5** uses Lemma 5.3 (p. 17). The liquid-welfare comparison bounds inefficiency by a function of an infimum.
2. **Theorem 5.5** uses Lemma 5.4 (p. 17). A characteristic equation controls the infimum for exponent 2n.

### Mechanized Padé Linear-Form Bounds and Verified 2-Adic Certificates for Collatz m-Cycles (m &lt;= 100) in Lean 4

Hamed Sadeghi · Evelyn Ma · Rama Kumar Pasumarthi

[Paper](https://hexagonmath.org/pdf/2612.00599v2) · [Publication](https://hexagonmath.org/2612.00599v2) · [TeX](https://hexagonmath.org/src/2612.00599v2) · [Lean](https://github.com/google-research/google-research/tree/49a903f099d140bc4793760b115ded6cc2845e2b/collatz_mcycles) · 10 pages · `cycles`

Under the finite convergence assumption through 2^71, the preprint excludes nontrivial shortcut Collatz cycles with at most 100 local minima. Here m counts local minima per period.

**Scope.** The result leaves larger cycles and divergent trajectories open. The authors report a Lean proof with an external convergence assumption and native evaluations above 91. The registry review covers the conditional theorem through 91 and the terminal bound only, plus four supporting statements.

1. **Theorem 1.1** uses Convergence through 2^71 (p. 2). Every positive integer up to this limit is assumed to reach one. A nontrivial cycle must stay above it.
2. **Lemma 3.1** uses Section 2 and Lemma 2.1 (p. 4). The odd and even runs around a period give a product bound for the logarithmic gap.
3. **Section 3** uses Lemmas 3.2 and 3.4 (p. 5). A cyclic shift and bounds on suffixes constrain the successive local minima.
4. **Case m ≤ 91** uses Lemma 3.5 and Theorem 4.1 (p. 6). The finite chain of inequalities forces the odd-step count to the threshold ruled out by the terminal logarithmic inequality.
5. **Cases 92 ≤ m ≤ 100** uses Lemma 5.1 and Table 2 (p. 8). The authors combine checker soundness with finite computations. The native evaluations add a separate trust requirement.

The terminal lemma and conditional theorem through 91 reach five and sixteen modules, respectively. Neither import closure contains placeholders or native evaluations. Main.lean uses collatz_conjecture_of_le_two_pow_71 from Spec.lean as an assumption. Spec.lean contains seven sorry tokens in total, including unrelated benchmark statements. The authors report 51 native checks for the bound through 100. There are 53 native_decide sites in the imported files. A lexical count does not establish how many the final proof uses. No kernel or interval verification ran in the atlas.

### Effective Simultaneous Padé Measures for 1, ln 2, ln 3

Hamed Sadeghi · Evelyn Ma · Rama Kumar Pasumarthi

[Paper](https://hexagonmath.org/pdf/2612.01142v1) · [Publication](https://hexagonmath.org/2612.01142v1) · [TeX](https://hexagonmath.org/src/2612.01142v1) · 7 pages · `measures`

Theorems 1.1 and 1.2 give explicit lower bounds for integer linear forms in 1, ln 2 and ln 3 at height H ≥ 2 and for |(K + L) ln 2 − K ln 3| with K ≥ 2 and L ≥ 1.

**Scope.** The paper reports exact rational and interval calculations. The Lean package treats the distinct terminal regime of the cycle argument. It does not formalize both general bounds.

1. **Section 3** uses Lemmas 2.2 and 3.1 (p. 3). The integral identities and denominator clearing furnish integer coefficients and small remainders.
2. **Lemma 5.1** uses Section 4 (p. 5). The authors use bounds on coefficients and remainders to exclude vanishing determinants.
3. **Theorems 1.1–1.2** uses Lemma 5.1 and finite checks (p. 6). The last section combines the determinant argument and finite interval verification to obtain explicit estimates.

The manuscript includes a verification script. Its dependency allows mpmath 1.3.0 or later. The file digest identifies version 1.3.0. The authors did not pin that version.

### Robust Passive Quantum Memory in Three Dimensions, Part I: Thermal and Zero-Temperature Perturbative Stability

Patrick Hayden

[Paper](https://arxiv.org/pdf/2611.21749v1) · [Publication](https://arxiv.org/abs/2611.21749v1) · [TeX](https://arxiv.org/src/2611.21749v1) · [Lean](https://github.com/pmhayden/passive-quantum-memory/tree/469790f90a50bb90cfce071cd5f0fd2e1e9beaf5) · 84 pages · `hayden`

Theorem 7.5 constructs a family of three-dimensional passive quantum memories. It treats thermal noise without static perturbations and weak, rapidly decaying perturbations at zero temperature separately.

**Scope.** Part I is a preprint. Section 8.2 previews simultaneous heat and perturbations. A second Lean target covers finite-range perturbations in a bounded inverse-temperature window and a logarithmic cooling regime. The separate Part II manuscript was not located. Appendix A details differences between the paper and the formal statements, including approximate ground-space invariance.

1. **Proposition 5.7(iii)** uses Theorem 5.5(ii) (p. 49). The classical free-energy estimate bounds Gibbs weight outside the safe subspace for the two error sectors.
2. **Theorem 5.8** uses Proposition 5.7(ii–iii) (p. 52). Local errors preserve the decoded observables on the safe subspace. The Gibbs bound controls the contribution from its complement.
3. **Theorem 7.4** uses Theorem 7.3(i–ii) (p. 67). The relative form bounds control the gap and splitting of the dressed energy levels at full perturbation strength.
4. **Theorem 7.4** uses Proposition 5.7(ii) (p. 67). The local commutator vanishes on the safe subspace before dressing, which leaves a tail estimate for the dressed observable.
5. **Theorem 7.5(I–II)** uses Proposition 2.6 and Theorem 3.9 (p. 70). The three-layer construction gives bounded geometry and relative cone acyclicity at the required scales.
6. **Theorem 7.5(I–II)** uses Definition 5.6 and Proposition 5.7 (p. 70). Embedding the code on open cubic boxes realizes local checks and a growing region of protection.
7. **Theorem 7.5(III)** uses Proposition 5.7(iii) and Theorem 5.8 (p. 70). At positive temperature with zero perturbation, Gibbs concentration and the dynamical bounds give a stretched-exponential lifetime under the specified baths.
8. **Theorem 7.5(IV)** uses Theorems 7.3 and 7.4 (p. 70). At zero temperature, weak perturbations with superpolynomial decay preserve a bulk gap and give superpolynomial memory lifetime for dressed observables.

The author reports comparator verification of two existential statements. We checked static imports and package revisions only. The two placeholder tokens occur in Challenge.lean, outside the Solution import closure. Solution.lean lines 279 and 314 are the targets. Appendix A, pages 76–78, maps their scope. No local execution or kernel replay.
