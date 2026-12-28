# P01–P42 · proof map

[Scope and checks](../README.md) · [Original propositions](../versions/02/spec) · [Final Lean source](../lean/).

K is [the exact kissing bound](../lean/FccKissing.lean), H is [the all-sites contact classification](../lean/FccFull.lean#L12), and R is [geometric rigidity on balls](../lean/FccWithRigidity.lean#L12). The letters indicate dependence on these results inside the companion. For the global theorem, [mainProof](../lean/FccFull.lean#L25) applies the earlier reduction to H. Use the [signature queries](../logs/CheckTargets.lean) to distinguish theorem arguments, concrete applications and the original proposition definitions.

|Block|Evidence in namespace Fcc|Input and scope|
|---|---|---|
|P01|[admissible](../lean/FccClaim.lean#L18)|Definition only. Energy divides the ordered sum by two. The lattice slope equation uses HasSum.|
|P02|[mainProof](../lean/FccFull.lean#L25), [assemble](../lean/FccAssembly.lean#L10)|K H R. Uniform below a κ-dependent threshold over α, V and positive N.|
|P03|[tailProof](../lean/FccTail.lean#L186)|Decay and integration under a.e. curvature and local absolute continuity.|
|P04|[packingProof](../lean/FccPacking.lean#L98), [shellCount](../lean/FccShellProof.lean#L102), [latticeSumProof](../lean/FccAnalytic.lean#L15)|Shell counts 12, 6 and 24. Packing bounds and absolute sums.|
|P05|Historical|[Accessible text](https://arxiv.org/pdf/1407.0692v1#page=8) only. No assertion in Lean about printed wording.|
|P06|[nonemptyProof](../lean/FccExample.lean#L328), [necessaryWidth](../lean/FccNarrow.lean#L160)|Second smooth family for every fixed positive κ, exact attractive tail from three. Necessary width below 56/10⁹. First bump example on paper.|
|P07|[pruningProof](../lean/FccAnalytic.lean#L20)|Quantitative core deletion, retaining a nonempty separated remainder.|
|P08|[degreeOfKissing](../lean/FccDegree.lean#L87)|K. Stability by compactness.|
|P09|[Goel.halesProof](../lean/FccFull.lean#L12), [rawPatchOfClassification](../lean/FccCompact.lean#L274), [classifiedOfHales](../lean/FccHales.lean#L35), [Goel.barlow_of_stars](../lean/FccGoelStack.lean#L184)|K H. Fixed radius, both inclusions and global layers from stars.|
|P10|[rawPatch.stars](../lean/FccMatch.lean#L55)|Contact bijection from a match and fullness. K H for existence.|
|P11|[upgradeProof](../lean/FccSolution.lean#L17), [starGrow](../lean/FccStarGrow.lean#L337), [seededBall](../lean/FccDescend.lean#L83)|Propagation from a given raw match. K H to supply the match.|
|P12|[cellProof](../lean/FccQuant.lean#L112), [cellKernel](../lean/FccCellProof.lean#L19)|Infinitesimal kernel and quantitative local estimate on both cells.|
|P13|[patchOfPacking](../lean/FccSolution.lean#L21)|K H. Physical type test uses six ordered far pairs.|
|P14|[layerShellProof](../lean/FccLayerShell.lean#L154), [rawPatch.middle](../lean/FccMatch.lean#L138)|Ideal table. K H for its physical application.|
|P15|[layer](../lean/FccLayerProof.lean#L14), [discrepancy](../lean/FccFluxProof.lean#L45), [collarOfPatch](../lean/FccMiddle.lean#L252)|Both graph identities. K H to apply at good sites.|
|P16|[chartsOfRigidity](../lean/FccContinuum.lean#L67)|K H R. Clean-scale charts including injectivity.|
|P17|[transportOfPatch](../lean/FccCubic.lean#L229), [frameSystemOfDescriptions](../lean/FccFrame.lean#L179)|K H. Proper frame system up to cubic symmetry.|
|P18|[transportOfFrames](../lean/FccTransport.lean#L367), [sitesOfTransport](../lean/FccLifts.lean#L97)|K H. Short relations, word sorting and bounded lifts.|
|P19|[meshConstruction](../lean/FccGradient.lean#L103), [constructionOfTransport](../lean/FccConstruction.lean#L16)|K H in application. Compatible interpolation before injectivity.|
|P20|[rigidityProof](../lean/FccWithRigidity.lean#L12), [poincareProof](../lean/FccPoincare.lean#L16), [lineAverageBound](../lean/FccLineAverage.lean#L55), [distortionOfFit](../lean/FccOscillation.lean#L99)|Ball Poincaré proved with constant 32. K H R for distortion of the constructed chart.|
|P21|[chartOfConstruction](../lean/FccNearest.lean#L92)|K H R. Coverage by nearest-image contradiction.|
|P22|[overlapProof](../lean/FccOverlap.lean#L209)|One-step star identification with exact compatibility. Iteration used at P32.|
|P23|[centreOfChart](../lean/FccCentres.lean#L51), [chartsAbove](../lean/FccCommon.lean#L29)|K H R for actual chart selection. Same lower bound on allowed collars.|
|P24|[partitionProof](../lean/FccPartition.lean#L47), [segmentedOfCover](../lean/FccSegmentCover.lean#L14)|Closed intersections, finite partition and tangencies.|
|P25|[cellDirections](../lean/FccUniform.lean#L13), [cellFactor](../lean/FccCellProof.lean#L47), [uniformChord](../lean/FccChordUniform.lean#L69)|Uniform right inverse after translation to a finite list of shapes.|
|P26|[reconstructionProof](../lean/FccPartition.lean#L78), [integrateSlices](../lean/FccSliceProof.lean#L64), [dilation](../lean/FccSliceProof.lean#L15)|Full radius √2 tube, covariance, signed mass, ℓ¹ and individual bounds. Separate axial optimum below.|
|P27|[transferBallEstimate](../lean/FccTransferBall.lean#L67), [defectEstimate](../lean/FccDefect.lean#L46), [strainOfRigidity](../lean/FccContinuum.lean#L23)|Local defect majorant of a supplied chart on radius 4r. R supplies alignment.|
|P28|[traceBalls](../lean/FccTraceEdge.lean#L85), [traceShort](../lean/FccTrace.lean#L18), [traceWord](../lean/FccTracePath.lean#L68)|Disjoint subballs in incident cells, reduced paths and Cauchy–Schwarz.|
|P29|[lengthEstimate](../lean/FccLengthProof.lean#L17), [bondStrainOfAlignment](../lean/FccNonlinear.lean#L108)|Norm identity and quadratic estimate. R supplies the required alignment.|
|P30|[retainedTaylor](../lean/FccRetained.lean#L25), [localStrainSum](../lean/FccMultiplicity.lean#L41)|R given charts. Taylor error for all finite lattice selections.|
|P31|[idealProof](../lean/FccIdeal.lean#L252)|Ideal ordered shell translated onto an unoriented edge, including both orientations.|
|P32|[interiorOfOverlap](../lean/FccInterior.lean#L73)|Exact transport to and from a deep edge, given charts.|
|P33|[boundaryOfInterior](../lean/FccBoundary.lean#L173), [stressAbove](../lean/FccStressProof.lean#L37), [stressOfChart](../lean/FccStressProof.lean#L75)|K H R for the combined estimates. Outgoing absolute mass charged to roots near defects.|
|P34|[omittedOfDegree](../lean/FccOmitted.lean#L154), [energyRows](../lean/FccRows.lean#L247)|K for the tail count and row decomposition given charts. K H R supply the charts.|
|P35|[collarOfPatch](../lean/FccMiddle.lean#L252), [assemblyOfGeometry](../lean/FccEnergy.lean#L30)|K H for the shallow shells, K H R for the joint estimate.|
|P36|[energyOfStress](../lean/FccPressure.lean#L50), [cancellation](../lean/FccCancellation.lean#L77), [slope_limit](../lean/FccExhaust.lean#L43)|Exact stationarity and ordered-edge normalization. K H R for full physical bounds.|
|P37|[coerciveProof](../lean/FccFull.lean#L18), [assemblyOfGeometry](../lean/FccEnergy.lean#L30), [coerciveOfAssembly](../lean/FccCoercive.lean#L80)|K H R. Collar fixed before κ.|
|P38|[exposureOfDegree](../lean/FccExposure.lean#L61), [surfaceProof](../lean/FccSurfaceGrid.lean#L14), [lowerOfDegree](../lean/FccDiscrete.lean#L182)|K for exposure and the deficiency bound (1−α)² N^(2/3)/4. K H R for the lower energy bound, where the weaker factor 1/25 already suffices.|
|P39|[boxLossProof](../lean/FccBox.lean#L148), [upperProof](../lean/FccUpper.lean#L117)|Basis boxes and every intermediate population.|
|P40|[ballOfSummable](../lean/FccBall.lean#L130), [latticeSumProof](../lean/FccAnalytic.lean#L15)|Closed FCC balls, convergence for each admissible potential.|
|P41|[cutProof](../lean/FccCut.lean#L297)|Full-rank periods, arbitrary valid nonempty motifs and box limit. Common refinement argument on paper.|
|P42|[quiet_rigid](../lean/FccPeriodRigid.lean#L115), [period_of_rigid](../lean/FccPeriod.lean#L51), [limitOfCoercive](../lean/FccPeriod.lean#L65)|K H R. Periodic lower bound, both equality directions and the finite-box defect argument.|

## Dependencies and alternatives

* The [count](../lean/ContactCount.lean) and [open cover](../lean/CoverAnnulus.lean) enter [the reduction](../lean/FccShellReduction.lean) with [the classification on a shell](../lean/FccAllStars.lean#L9). This last step constructs [a great hexagon](../lean/FccFindHexagon.lean) and uses [the completion](../lean/FccRingCompletion.lean). The [Poincaré proof](../lean/FccPoincare.lean) is used together with R. The [assembly](../lean/FccCrystallization.lean) gives the infimum and periodic conclusions.
* The frozen [areaClaim](../lean/FccEstimates.lean) describes a separate Hausdorff measure argument. It has no unconditional Lean proof here and is unused by the final theorem. Section 14.7 instead proves the original surfaceClaim by [volume](../lean/FccMeshVolume.lean), [opposite exits](../lean/FccMeshExits.lean), [incidences](../lean/FccMeshBound.lean) and [a scalar estimate](../lean/FccMeshConstants.lean). The signature file checks both routes from the surface counts to energy.
* Section 12.1 has its own proof [axialOptimal](../lean/FccAxialOptimal.lean). It combines [the two displacement tests](../lean/FccAxialLower.lean) with [an attaining octahedral chain](../lean/FccAxialUpper.lean). It uses no packing or rigidity input. The maximum is over distinct unoriented edges, and the minimum peak applies among mass minimizers only. This assertion is outside the original 36 intermediate targets.
