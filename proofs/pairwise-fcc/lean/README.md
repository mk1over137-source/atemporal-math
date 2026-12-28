# Lean reading guide

Start with the [hypotheses and conclusions](FccClaim.lean) and the [final assembly](FccFull.lean). The [proof map](../review/matrix.md) follows P01–P42. The [queries](../logs/CheckTargets.lean) include conditional statements, their applications and the closed endpoints. See [reproduction](../checks/REPRODUCTION.md) for the toolchain and commands.

## Crystallization

The type of `Fcc.mainProof` is `Fcc.mainClaim`. For every fixed κ > 0 the three positive constants in this proposition precede the choices of width, admissible potential and cluster size. The statement includes summability, a two-sided surface-order bound on the infimum for each positive size, convergence along closed FCC balls and the periodic equality criterion. `Fcc.coerciveProof` proves the separate quantitative estimate for separated configurations.

The proof builds the [kissing bound](FccKissing.lean), the [rigidity estimate on balls](FccWithRigidity.lean) and the [all-sites classification](FccFull.lean#L12). The intermediate theorem `mainOfHales` accepts the classification as a hypothesis. The final proof supplies `Fcc.Goel.halesProof`. This step uses the two spherical estimates, the [local classification](FccAllStars.lean) and [Goel's passage to layers](FccGoelStack.lean).

The coordinate-exit count and three-projection bound in P38 follow Dave Goel's [Exposed.lean](https://github.com/david44hello/paper_3d-steep-lennard-jones-crystallization/blob/88417dd9481d309e49e7894b95a5f721a6781aad/lean/Crystal/Proofs/Exposed.lean#L16-L69) and [Projection.lean](https://github.com/david44hello/paper_3d-steep-lennard-jones-crystallization/blob/88417dd9481d309e49e7894b95a5f721a6781aad/lean/Crystal/Proofs/Projection.lean#L20-L133). [FccDiscrete](FccDiscrete.lean) bounds the number of deficient sites below by N^(2/3)/25. The [separate proof](FccSurfaceGrid.lean) obtains (1−α)² N^(2/3)/4 using both exits. There is no assertion of optimality for the factor 1/4.

## Other entry points

* [Theorem 2](FccPartition.lean) gives exact first variations supported in the radius-√2 tube, uniformly bounded coefficients and linear total absolute mass. [Dilation](FccSliceProof.lean) supplies the matching order from below. [Proposition 12.1](FccAxialOptimal.lean) treats the exact mass on a cubic axis and the least peak among mass minimizers.
* [FccExample](FccExample.lean) proves the smooth family with exact attractive tail for every fixed positive κ. [FccNarrow](FccNarrow.lean) proves the necessary restriction α < 56/10⁹. This upper bound on admissible widths does not supply the sufficient threshold.
* The import graph of FccFull contains 632 modules. The 13 others address the example and width restriction, the axial calculation and the separate surface estimate. All 645 undergo the same checks.

[Provenance](PROVENANCE.md) describes the source groups, changes and [third-party credits](NOTICE). It links both the port and the [upstream geometric reduction](https://github.com/bigdog69-lab/open-math-agents/blob/14d5320024ad869589bf68b3d46ccf25826f0949/research/chemistry/four-neighbours-lean/sources/GeometricReduction.lean).
