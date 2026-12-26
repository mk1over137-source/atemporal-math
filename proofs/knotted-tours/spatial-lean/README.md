# Spatial tours and the local limit in Lean

Mohan Kolli (https://orcid.org/0009-0008-0270-2045) · 25 December 2026 · Lean 4.37.1

OpenAI Codex developed these proofs for the paper. Claude added [StraightConway](StraightConway.lean) on 25 December. Each entry names the endpoint to inspect. The hypotheses are in the source and in the `verification/audit-*.log` files.

## What the statistic is

No Conway polynomial and no knot invariant is defined in this project. The statistic is the signed two-arrow sum of the projection to the first two coordinates. It is called `arrows`, `gauss` or `value`, depending on the file. It runs over the ordered pairs of crossings that a based tour meets in the order under, over, over, under, and adds the products of their signs. By the Gauss diagram formula of Polyak and Viro this sum is the second Conway coefficient a₂ of the knot. That formula is cited and is not proved here.

Theorems with `coefficient` in their name, such as `StraightTour.coefficients`, `StraightTour.random_coefficients` and `SharpTour.PathBounds.coefficient`, concern the structure `GaussFormula.Conway`. This is a list of axioms for polynomials attached to formal lists of arrows. `GaussFormula.quadratic_system` satisfies them on all lists. These theorems restate the results on the two-arrow sum and say nothing about a₂ of a knot. Do not cite them for a₂.

## From the sum to the Conway coefficient

[StraightConway](StraightConway.lean) states the consequences for a₂ of straight embeddings with one hypothesis, `PolyakViro a2`. It says that `a2` is an integer function on the subsets of three-space, that it is unchanged by ambient isotopy, and that on every closed polygon with a regular projection it equals the two-arrow sum. The hypothesis is the cited theorem.

* `straight_headline` gives absolute constants c, C > 0 such that for every straight embedding of the complete graph on n ≥ 3 vertices each value of a₂ is taken by at most a fraction C/n² of the (n−1)! cyclic orders, and some value is taken by at least a fraction c/n². Four vertices may be coplanar.
* `straight_types` uses only one consequence of the hypothesis: the signed sums of two regular polygons agree if the polygons are ambient isotopic. At most a fraction C/n² of the cyclic orders give polygons ambient isotopic to a given set, and at least n²/C cyclic orders give polygons that are pairwise not ambient isotopic.
* `straight_crossing` bounds the fraction of cyclic orders with crossing number at most s by C(1+s²)/n². It assumes in addition that a₂ is at most the square of the crossing number in absolute value.
* `straight_finite` gives an earlier and weaker form of Proposition 11 of the paper for a₂.
* `any_frame` does not use the hypothesis. It concerns polygonal edges and the two-arrow sum. The upper bound holds in every projection that is good for the corners. `SharpTour.spatial` gives it only in a projection chosen by the theorem, in which triple points are not excluded. To pass to a₂ for polygonal edges one still needs a good projection without triple points and the formula of Polyak and Viro for such polygons. Both are paper steps, and so is the passage from tame to polygonal edges.

## Geometry and finite counts

* [LinkParityDraw](LinkParityDraw.lean) proves the rank estimate for projections of polygonal spatial complete graphs. The vertex map must be injective, each route must join the specified endpoints and edges on disjoint vertices must be disjoint in space. The file constructs a suitable frame. The argument proves parity of the disjoint triangle sum and the tetrahedral relation needed by [TriangleRank](TriangleRank.lean).
* [LinkSignedMotion](LinkSignedMotion.lean) proves signed invariance through polygonal motions. [LinkCurvePolygon](LinkCurvePolygon.lean) allows curved intermediate images and different subdivisions at the endpoints. The final sides have finite pairwise intersections. The target traversals carry the orientation and multiplicity of the initial cycles. This is a statement about the algebraic overcrossing count defined here.
* [PlaneNullKernel](PlaneNullKernel.lean) and [PlaneNullCross](PlaneNullCross.lean) establish infinite rank for the averaged real L² operator with a plane-null probability law on three-space. The kernel uses the project's signed crossings in a fixed projection and an extension on exceptional inputs. The finite-sample criterion requires positive sample size.
* [EightTrialsSigned](EightTrialsSigned.lean) supplies the 10/63 local probability estimate. [CassonGaussTour](CassonGaussTour.lean) and [GaussProposition](GaussProposition.lean) apply the finite estimates to the two-arrow sum and diagram classes. With X binomial with ⌊n/8⌋ trials of probability 10/63 and p the largest atom, they are 1−p ≥ P(X ≥ 2)/16 and p² ≤ 1032696/(5n), and the complement of any atom exceeds 1/840 from 16 vertices. This is an earlier and weaker form of Proposition 11 of the paper. The proposition also claims p ≤ E β(X), p² < 8899/n and the thresholds for 1/4 and 1/2. These are not proved in Lean. The equivalence between ambient knot types and the diagram relations is not proved either.
* [Exchange](Exchange.lean) proves the abstract exchange formula under explicit signed passage hypotheses. [PolygonMotion](PolygonMotion.lean) handles regular parts of the vertex motion. These do not yet construct the required generic sweep for every pair of polygonal paths.
* [MinorSpatial](MinorSpatial.lean) gives the geometric determinant witness using 28r+3 vertices. [MinorSampling](MinorSampling.lean) gives a positive threshold and an exponential exceptional probability for the conditional sample from a uniform ordering, for r ≥ 1 and n ≥ 32r.
* [SamplingMoment](SamplingMoment.lean), [SamplingPermutation](SamplingPermutation.lean) and [SamplingBlock](SamplingBlock.lean) give the two block-sampling estimates for independent records and sampling from a permutation.

## Characteristic functions and local laws

* [SignInterval](SignInterval.lean) proves the finite sign interval estimates for Walsh expansions. [Trigap](Trigap.lean) gives a phase gap of min(1,4γ)/1152. [TrigapDelete](TrigapDelete.lean) proves monotonicity on deleting coordinates.
* [ShuffleCSSix](ShuffleCSSix.lean) iterates Cauchy–Schwarz through six groups of independent choices. [ShuffleOrder](ShuffleOrder.lean) obtains the power-64 estimate from the sixfold identity. It proves the exceptional shuffle estimate by counting the fraction of marked triples and bounding its change under a transposition. The order and frequency estimates below apply to the projected two-arrow sum.
* [LatticeScale](LatticeScale.lean) packages the scale estimates in `LatticeLimit.shape`. Its constants are stated after the sequence of laws. The uniform forms are `LatticeLimit.High.upper` and `LatticeLimit.central`.
* [LatticeResult](LatticeResult.lean) combines the analytic conclusions in `LatticeLimit.quadratic_law`. Its four inputs are weak convergence of the quadratic rescaling, decay on one period, even moment bounds and a lower probability estimate on short intervals. [LatticeWindow](LatticeWindow.lean) gives the exact interval hypothesis. The proof derives the two-sided bounds on a logarithmically growing window, a global upper bound, a smooth positive density, convergence of every difference, peak and moment convergence, moment indeterminacy, and the critical residue limit. [LatticeLocal](LatticeLocal.lean) also works at general scales under the indicated inputs.
* [LatticeResidue](LatticeResidue.lean) proves a uniform error estimate for moduli q no larger than the scale and convergence for q/T tending to zero from above. [LatticeCritical](LatticeCritical.lean) proves summability and convergence to the periodized density when the scaled modulus tends to a positive real.
* Both [AtomCorollaries](AtomCorollaries.lean) implications retain their stated model inputs. The analytic estimates do not on their own give the required uniform hypotheses for the petal, grid or random polygon models.

## Quadratic scale for the largest atom

* [ShuffleWalk](ShuffleWalk.lean), [ShuffleSorted](ShuffleSorted.lean) and [ShuffleRoles](ShuffleRoles.lean) handle an arbitrary background and the six possible orders. [ShuffleBlocks](ShuffleBlocks.lean), [ShufflePad](ShufflePad.lean) and [ShuffleTourBound](ShuffleTourBound.lean) use complete blocks of sixteen and keep the final incomplete block fixed. The two-arrow statistic satisfies the order estimate.
* [DyadicPackLemma](DyadicPackLemma.lean) treats weighted finite laws. [DyadicBridge](DyadicBridge.lean) supplies the application to the shuffle. [SharpFourier](SharpFourier.lean) controls integer atoms and residues. [SharpScale](SharpScale.lean), [SharpSum](SharpSum.lean) and [SharpGrid](SharpGrid.lean) assemble the estimates using fixed rank 102400, depth nine times the rank and a summable bound over the scales.
* [SharpUpper](SharpUpper.lean) gives a uniform upper bound for integer-valued sums from reciprocal crossing data satisfying the specified minor conditions. Its theorem `SharpTour.spatial` constructs a single projection and traversal for polygonal routes with injective vertices and disjoint independent edges. It bounds both signed atoms and diagram classes. For every good projection see `StraightConway.any_frame`. These route hypotheses allow self-contacts and contacts between incident edges. Use the actual embedding hypothesis when interpreting polygons as knots.
* [ObservableLaw](ObservableLaw.lean) relates the measurable random statistic to the diagram sum. [SharpObservable](SharpObservable.lean) gives upper bounds for independent samples from a common plane-null law, including an outer probability estimate for a fixed diagram class. [RunCancel](RunCancel.lean), [RunCount](RunCount.lean) and [RunSecond](RunSecond.lean) prove the second moment estimate by reversing an edge in the expanded square and counting the remaining terms. It holds over permutations of any straight vertex list.
* [RunHeadline](RunHeadline.lean) proves matching bounds on the largest atom of the signed sum for fixed general-position data satisfying `Projected` and for plane-null independent samples. The constants are absolute. [RunRandom](RunRandom.lean) transfers both bounds to any normalized polynomial system admitting the regular diagrams.

## Straight embeddings and the ambient quotient

* [CameraDepth](CameraDepth.lean) separates the depths before applying the camera. [CameraProjected](CameraProjected.lean) records the obstruction without that step. [CameraClear](CameraClear.lean) avoids simultaneous crossings and [CameraMotion](CameraMotion.lean) constructs a continuous family of homeomorphisms with jointly continuous inverses.
* [GraphHat](GraphHat.lean) builds Lipschitz functions that interpolate the vertex labels along each edge. [GraphDense](GraphDense.lean) and [GraphShift](GraphShift.lean) let us perturb a straight embedding to general position. [GraphRegular](GraphRegular.lean) constructs one ambient motion of three-space taking all the edges to a regular representative and proves both atom bounds for the signed statistic on that representative. Coplanar quadruples in the original embedding are allowed.
* [GraphPolygon](GraphPolygon.lean) transports the entire polygon. [GraphCircle](GraphCircle.lean) proves the polygon is the image of an embedded circle for n ≥ 3, using a copy of the circle concatenation lemma from the [petal project](https://github.com/mk1over137-source/atemporal-math/blob/main/proofs/petal-count/lean/README.md). [GraphCyclic](GraphCyclic.lean) proves that the uniform labelled law of a rotation-invariant statistic equals its law on the (n−1)! directed cyclic orders.
* [GraphBound](GraphBound.lean) and [GraphClasses](GraphClasses.lean) transfer these bounds to cyclic tours and the ambient quotient **under explicit hypotheses**. [GraphCoherence](GraphCoherence.lean) identifies the exact condition for this transfer. The two-arrow sum must agree on ambient isotopic regular polygons, including changes of basepoint. That condition is not proved in Lean. It follows from the hypothesis `PolyakViro` by `StraightConway.PolyakViro.coherent`. [GaussRealization](GaussRealization.lean) constructs a quadratic polynomial system on all arrow lists. The mixed relation admits an empty diagram witness, so this construction supplies no identification with a particular geometric smoothing or the higher coefficients of the classical polynomial.

## Reproduction

Use the supplied toolchain and Python 3.11 or newer. Run these commands from this directory.

```sh
shasum -a 256 -c verification/SOURCES.sha256
lake exe cache get
python3 -IB verify.py
```

The checker compares all package checkout revisions with the manifest, builds in a fresh directory and uses Lean's kernel to replay project constants together over a Mathlib environment. The [driver](tools/Replay.lean) is separate from the proof imports. Identical equation theorems generated in several modules are compared before replay. The replay log lists compiler-generated recursive auxiliaries outside the logical kernel. Each source declaration, including private helpers, is checked in its module with an axiom report. Only propext, Classical.choice and Quot.sound are accepted. Both Mathlib lint runs must pass for every module. The checks use cached dependencies.

## Origin

Mohan Kolli directed the work. OpenAI Codex developed the files. Anthropic's Claude compared the statements with the paper and wrote StraightConway, which states the one classical fact as a single hypothesis. No human specialist has read the statements or the proofs.
