# Sharp free energy, equality and stability for the one-dimensional logarithmic gas

Mohan Kolli ([ORCID](https://orcid.org/0009-0008-0270-2045)). The Thermal formalization was developed with OpenAI Codex. The original LogGas formalization, developed with Anthropic's Claude, supplies the static inequality and the starting one-particle sharpness example. No independent specialist has reviewed this work.

**Result.** Theorems 2 and 3 of the main paper give the following combined bound on the line and circle for every $N\geq 1$ and every inverse temperature $\beta>0$. Put $\gamma=\beta/2$. Then

$$
\beta\,\mathbb E_P H_N + \mathrm{Ent}(P)\ \geq\
\gamma D(\rho)+(1-\gamma)\mathrm{Ent}(\rho)-c_N(\beta)
$$

and the **least uniform cost** is

$$
c_N(\beta)=\gamma N\log(2\pi)+
\begin{cases}
\log\left(\Gamma(1+\gamma N)/\Gamma(1+\gamma)^N\right)+(1-\gamma)N\log N,&0<\gamma\leq 1,\\
\log(N!),&\gamma>1.
\end{cases}
$$

Here $H_N$ sums $-\log d(x_i,x_j)$ over unordered pairs. $D(\rho)$ integrates the same kernel against $\rho\otimes\rho$ without a factor of one half. Entropy integrates $f\log f$. Use ordinary Lebesgue measure on the line and arc length of mass $2\pi$ with chord distance on the circle. The diagonal is null under the density laws. Changing the kernel there has no effect.

## What Lean checks

| Entry point | Scope |
| --- | --- |
| [Thermal.line_free_energy](Thermal/FullLine.lean) | Every nonnegative measurable probability density $P$ with measurable nonnegative summed marginal $\rho$, finite $\int\rho\log^+\rho$ and $\int\rho\log(1+|x|)$. |
| [Thermal.circle_free_energy](Thermal/FullCircle.lean) | Same class on the circle, dropping the log moment. |
| [Thermal.line_optimal and Thermal.circle_optimal](Thermal/Optimal.lean) | Each asserts `IsLeast` for the set of admissible constants, with only positive $N$ and $\beta$ as inputs. The definitions in this file spell out the quantified laws. |
| [Thermal.Sharp.attains](Thermal/Sharp.lean) and [Thermal.Sharp.line_attains](Thermal/InverseSharp.lean) | Equality for the circular ensemble with uniform marginal and its line image with summed marginal $N/[\pi(1+x^2)]$ in the branch $0<\beta\leq2$. |
| [Thermal.Packet.counterexample](Thermal/PacketOptimal.lean) | For any smaller cost at any temperature, a finite admissible line law violating the proposed improvement. The same cost transfers to the circle. |

The joint law can be nonsymmetric. The summed marginal is an equality of measures, so its mass is automatically $N$. Neither smoothness nor strict positivity is imposed on the initial density. [ExtendedIntegral](Thermal/ExtendedIntegral.lean), [ExtendedLine](Thermal/ExtendedLine.lean) and [ExtendedCircle](Thermal/ExtendedCircle.lean) use positive and negative parts separately and show that the negative parts are integrable. If a positive part diverges, the right side of the Lean inequalities is genuinely $+\infty$. The finite-integral formulations are [line_bound](Thermal/AllTemperatures.lean) and [circle_all](Thermal/InverseAll.lean).

The constant is optimal over all admissible densities. The [two equality equivalences](Thermal/EqualAll.lean) use exactly the admissibility hypotheses of the bounds. [Profiles](Thermal/EqualProfiles.lean) gives the allowed summed marginal, and the normalized [Gibbs density](Thermal/GibbsWeight.lean) specifies the entire joint law. For $0<\beta<2$ all $N$ disk parameters must coincide. At $\beta=2$ they can be arbitrary and repeated. Above two the only possible size is one, with the same equality cases as at two. All equalities of densities are almost everywhere. The line uses Cayley coordinates.

**Converse and existence.** [Thermal.realize_profiles](Thermal/EqualRealize.lean) assumes only a positive particle count, an allowed exponent and a list of disk parameters with the required coincidence. It constructs a unit-mass normalized law with precisely that intensity, proves the two extended equalities, and verifies admissibility of its line pullback. See [AttainsBoth](Thermal/EqualTransfer.lean) for the expanded conclusion. The convention is $K_a(z)=(1-|a|^2)/|1-az|^2$, with disk center $\bar a$.

## Relative entropy stability for every particle count

Theorem S8 concerns $N\ge 1$, $0<\gamma=\beta/2<1$ and finite joint entropy and interaction. [CircleData](Thermal/StabCircleData.lean) and [Cayley.LineData](Thermal/CayleyTransfer.lean) give the precise classes. The line includes a logarithmic moment. The proofs require neither symmetry nor positive lower bounds on the density.

Use [StabFrame](Thermal/StabFrame.lean) in the namespace Thermal.Stability.

- **centred** gives $c(K+M)\le F$ and $cK\le F\le K$ whenever the first circular moment vanishes and $F<c$. The constant is uniform over the admissible class at fixed particle count and exponent. In particular it works in every centred frame: combine it with CircleData.move for disk shifts, and note that a common rotation changes neither $K$ nor $F$. One positive witness serves as both coefficient and threshold.
- **circle_stability** and **line_stability** choose a common shift, give the two bounds involving $K$ and control the original joint density in $L^1$ by $\sqrt{2F/c}$ against the pulled-back ensemble. The disk parameter in the code is conjugate to the parameter in the displayed centring map. On the line the shift follows Cayley transport.
- [Definitions](Thermal/StabDefs.lean) use the difference between the energy plus joint entropy and the sharp lower bound. [joint_eq_integral](Thermal/StabTangentJoint.lean) identifies the expanded $K$ with the relative entropy integral. [Transport](Thermal/StabCenterTransfer.lean) preserves the deficit and pushes forward the law.

The second proof in §S5 follows [the improvement of the first angular test](Thermal/StabTrial.lean), [recovery of each fixed mode](Thermal/StabModes.lean), [the product comparison](Thermal/StabTangentLimit.lean), [the logarithmic truncation](Thermal/StabCompactEnergy.lean) and [the contradiction](Thermal/StabCoercive.lean). It proves existence of a positive constant. The first proof's $c=\eta/2$, the threshold-free one-particle refinement, the full tilted tangent inequality and Theorem S9 on the critical threshold remain on paper.

**Scope.** The equality criterion is (5.2) in the main paper. The geometric reformulation in terms of arbitrary Möbius images, the translation to sums of Cauchy densities and the explicit Gibbs formula with the line kernel are justified in the text. LogGas proves the finite-energy static inequality and sharp examples. The full static classification and exact deficit, the stability results in Section 8 of the main paper and the supplement beyond Theorem S8 are outside the formal claims. Conjecture S1, equation (S1.1), concerns independent weights and remains open at general weights outside the proved intervals for each $N\ge4$. This theorem concerns the one-dimensional logarithmic kernel. It does not determine the three-dimensional Coulomb constant.

## Route through the code

1. [Weighted](Thermal/Weighted.lean) and [AngularAdjoint](Thermal/AngularAdjoint.lean) construct the polynomial inner product and prove the adjoint identity for the angular operator. Rotation of a regularized weight justifies integration by parts at collisions. The operator and commutator follow Dunkl and Lapointe–Vinet.
2. The graded construction realizes backward shifts in finite homogeneous blocks. [AngularBoundary](Thermal/AngularBoundary.lean) passes finite quadratic trial estimates to functions approximated together with their Euler derivative. This avoids a global unbounded-operator domain assumption.
3. [AngularSum](Thermal/AngularSum.lean) and [AngularEstimate](Thermal/AngularEstimate.lean) use an analytic trial from the outer factor of the evolving input density. The summed gain is an exact slope and score expression. Integrating cancels the slope, giving [poisson_sign](Thermal/AllTemperatures.lean) through [OuterRate](Thermal/OuterRate.lean). The earlier conditional model and abstract equality lemmas are retained separately.
4. [DysonMeasure](Thermal/DysonMeasure.lean) normalizes the reference measure, using an integer constant-term recurrence and compact moment comparison for real powers. [PoissonEvolution](Thermal/PoissonEvolution.lean), [PotentialBoundary](Thermal/PotentialBoundary.lean) and [PotentialClosure](Thermal/PotentialClosure.lean) provide the actual evolution and rough initial limit. The convergence along a sequence suffices for Fatou's lemma. The Gibbs comparison uses the summed marginal.
5. [CayleyModel](Thermal/CayleyModel.lean) and [InverseAll](Thermal/InverseAll.lean) combine the endpoint at two, the static LogGas theorem and both coordinate transfers. No three-particle interval check is needed.
6. For $\beta>2$, [PacketCut](Thermal/PacketCut.lean) truncates and renormalizes a one-particle Cauchy law. [PacketTranslate](Thermal/PacketTranslate.lean) separates copies and [PacketMixture](Thermal/PacketMixture.lean) averages their products over permutations. Disjoint supports give the exact joint entropy correction $-\log(N!)$. All cross interactions cancel.

### Equality

- [Gibbs equality](Thermal/EqualGibbs.lean) and [saturation on the whole path](Thermal/EqualGibbsGap.lean) reduce equality to vanishing rate and the normalized law.
- [Vary one analytic test](Thermal/EqualVariation.lean), [recover collective moments and the scalar recurrence](Thermal/EqualRecurrence.lean), [solve for roots](Thermal/EqualRoots.lean), [exclude the boundary](Thermal/EqualRootsDisk.lean) and [identify the summed marginal](Thermal/EqualIdentify.lean).
- [Disk transport](Thermal/EqualDiskLaw.lean) and [its marginal](Thermal/EqualCommonMarginal.lean) handle common parameters. At two, [rational orthogonality](Thermal/EqualRational.lean), [the exact partition integral](Thermal/EqualMany.lean) and [the determinant intensity](Thermal/EqualIntensity.lean) handle every list.
- [Strictness above two](Thermal/EqualHigh.lean) uses an antipodal variation that fixes even the individual marginals. [Extended equality](Thermal/EqualAll.lean) also rules out spurious equality in the infinite branches.

## Reproduce

This folder holds the complete LogGas and Thermal libraries.

Run from the project directory with Python 3.11 or later, Git and Elan. Preserve the Lake manifest.

~~~sh
shasum -a 256 -c verified/SOURCES.sha256
lake exe cache get
python3 -IB verify.py verification
diff -u verified/SOURCES.sha256 verification/SOURCES.sha256
~~~

Lean 4.37.1 is pinned at `6be762c4573d467cf3159beda61a8e74cc269a36` with Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The script checks dependency revisions, builds project modules in a temporary directory, reuses the Mathlib dependency cache, rejects warnings and verifies the kernel replay list. The audit copies each Thermal source and adds type and transitive-axiom queries for named source declarations and structure fields. The lint copies include full Mathlib and both default and unused-argument checks. The older LogGas sources are rebuilt and replayed. Relative to the original static proof, the only change in those Lean files drops an unused probability instance in lawEnergy_rotate. They do not contribute to the Thermal lint and audit counts.

The [selected key theorem signatures and axiom reports](verified/key-theorems.log) are verbatim excerpts from the clean audit of 1,357 named Thermal declarations and fields. The [verification summary](verified/verify.log) and [source hashes](verified/SOURCES.sha256) identify the checked run. Only `propext`, `Classical.choice` and `Quot.sound` are permitted by the audit. The temperature and stability proofs use no numerical certificate. No independent specialist has reviewed the proofs.
