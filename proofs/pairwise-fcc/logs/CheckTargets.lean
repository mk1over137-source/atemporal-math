import FccSpec
import FccClaim
import FccCharts
import FccEstimates
import FccBond
import FccStack
import FccStress
import FccInterfaces
import FccAssembly
import FccSliceProof
import FccLengthProof
import FccShellProof
import FccFluxProof
import FccLayerProof
import FccSymmetry
import FccCancellation
import FccSegmentProof
import FccMean
import FccPullback
import FccFamilyProof
import FccLower
import FccSkew
import FccFactor
import FccCover
import FccOctaKernel
import FccNonlinear
import FccTetra
import FccAxes
import FccOpposites
import FccCellProof
import FccExposure
import FccSegmentCover
import FccCoercive
import FccUniform
import FccSurface
import FccReduction
import FccTail
import FccPacking
import FccGrid
import FccSeries
import FccWeight
import FccGlue
import FccAffine
import FccHalfGrid
import FccCross
import FccPrune
import FccAnalytic
import FccBox
import FccClassify
import FccInterpolant
import FccInterpolateCells
import FccBrick
import FccBrickCorners
import FccMeshCover
import FccMeshParent
import FccCellChord
import FccRebase
import FccChordUniform
import FccMeshIntervals
import FccPartition
import FccExample
import FccUpper
import FccFiniteReduction
import FccIdeal
import FccCut
import FccBall
import FccDegree
import FccCollar
import FccCentres
import FccLayerShell
import FccMultiplicity
import FccTaylor
import FccOmitted
import FccShellWindow
import FccShellError
import FccShellSum
import FccPeriodCost
import FccPeriodChart
import FccPeriodRigid
import FccPeriod
import FccLimitReduction
import FccRetained
import FccWord
import FccMove
import FccBoundary
import FccEmit
import FccRootSum
import FccRootNear
import FccInterior
import FccOverlap
import FccCommon
import FccStressProof
import FccDiscrete
import FccChanges
import FccTransmit
import FccForce
import FccTotalLoss
import FccExhaust
import FccRows
import FccPressure
import FccMiddlePatch
import FccMiddle
import FccEnergy
import FccCrystallization
import FccBallMean
import FccOscillation
import FccQuantRotate
import FccQuantLinear
import FccQuant
import FccTransport
import FccSite
import FccLifts
import FccNearest
import FccUniformChart
import FccGradientBound
import FccGradient
import FccFrame
import FccConstruction
import FccTraceCell
import FccType
import FccCubic
import FccMatchRaw
import FccMatch
import FccMeshData
import FccTraceEdge
import FccTracePath
import FccTrace
import FccAlignment
import FccDefectWeights
import FccDefectCell
import FccDefect
import FccRigidInput
import FccContinuum
import FccGrowInput
import FccCompact
import FccDescend
import FccGrowLevel
import FccGrowFit
import FccGrowRigid
import FccStarGrow
import FccGoelSites
import FccGoelStars
import FccGoelHex
import FccGoelLayer
import FccGoelStack
import FccHales
import FccSolution
import FccLineSlice
import FccNarrow
import FccLineAverage
import FccPoincarePieces
import FccPoincareLine
import FccPoincareMean
import FccPoincare
import FccResult
import FccAxial
import FccAxialData
import FccAxialLower
import FccAxialUpper
import FccAxialOptimal
import FccKissingBasic
import FccKissingCore
import FccCapData
import FccCapBounds
import FccCapHigh
import FccCapHeavy
import FccCapBudget
import FccCapLift
import FccKissing
import FccWithKissing
import Rigidity.BabyKorn
import Rigidity.Basic
import Rigidity.CZDecomposition
import Rigidity.CZDensity
import Rigidity.CZDuality
import Rigidity.CZExtension
import Rigidity.CZHarmonic
import Rigidity.CZInterpolation
import Rigidity.CZLp
import Rigidity.CZOffDiag
import Rigidity.CZOperator
import Rigidity.CZPotential
import Rigidity.CZProjection
import Rigidity.CZSplit
import Rigidity.CZWeak
import Rigidity.CofDist
import Rigidity.Cube
import Rigidity.CubeQ
import Rigidity.FJM
import Rigidity.FJMAffine
import Rigidity.FJMInterior
import Rigidity.FJMLp
import Rigidity.Frobenius
import Rigidity.HarmonicDeriv
import Rigidity.HarmonicEstimates
import Rigidity.HarmonicHessian
import Rigidity.HarmonicLp
import Rigidity.HarmonicMatrix
import Rigidity.HarmonicRigidity
import Rigidity.HarmonicRigidityAux
import Rigidity.HarmonicRigidityScaled
import Rigidity.HarmonicSmooth
import Rigidity.HarmonicSplit
import Rigidity.HarmonicSplitAux
import Rigidity.Korn
import Rigidity.KornAffine
import Rigidity.KornCube
import Rigidity.KornHarmonic
import Rigidity.KornHarmonicCube
import Rigidity.KornHarmonicLp
import Rigidity.KornLp
import Rigidity.KornPoincare
import Rigidity.KornWhitney
import Rigidity.KornWhitneyLp
import Rigidity.Liouville
import Rigidity.Localization
import Rigidity.Mollifier
import Rigidity.Piola
import Rigidity.PiolaSplit
import Rigidity.PiolaSplitLp
import Rigidity.PiolaWeak
import Rigidity.Truncation
import Rigidity.TruncationAux
import Rigidity.TruncationBad
import Rigidity.TruncationDefs
import Rigidity.TruncationGeom
import Rigidity.TruncationLip
import Rigidity.TruncationSO
import Rigidity.WeakClassical
import Rigidity.Weyl
import Rigidity.Whitney
import Rigidity.WhitneyPartition
import Sobolev.ChainBound
import Sobolev.ChartCoordinates
import Sobolev.DeGiorgi.Common
import Sobolev.DeGiorgi.Foundations
import Sobolev.DeGiorgi.SobolevChainRule
import Sobolev.DeGiorgi.SobolevSpace
import Sobolev.DeGiorgi.SobolevSpace.Approximation
import Sobolev.DeGiorgi.SobolevSpace.PositivePartPrelude
import Sobolev.DeGiorgi.SobolevSpace.WeakDerivatives
import Sobolev.DeGiorgi.SobolevSpace.Witnesses
import Sobolev.DeGiorgi.StampacchiaTruncation
import Sobolev.DeGiorgi.UnitBallApproximation
import Sobolev.DeGiorgi.UnitBallApproximationCore
import Sobolev.DeGiorgi.UnitBallApproximationCore.Approximation
import Sobolev.DeGiorgi.UnitBallApproximationCore.Dilation
import Sobolev.DeGiorgi.UnitBallApproximationCore.Profiles
import Sobolev.DeGiorgi.UnitBallApproximationCore.Rescaling
import Sobolev.DeGiorgi.WholeSpaceSobolev
import Sobolev.LipschitzSet
import Sobolev.LipschitzWeak
import Sobolev.MeyersSerrin
import Sobolev.PartitionOfUnity
import Sobolev.Poincare1D
import Sobolev.PoincareBox
import Sobolev.PoincareBoxSobolev
import Sobolev.WeightedPoincare
import Sobolev.WeightedPoincareBoundary
import Sobolev.WeightedPoincareLocal
import Sobolev.WeightedPoincareSobolev
import Sobolev.WeightedPoincareVector
import Sobolev.ZeroSetP
import FccBallChart
import FccExtendPieces
import FccSquaredBall
import FccTransferBall
import FccWithRigidity
import BitGrid
import ContactCount
import Counting
import CoverAnnulus
import Covering
import Cycle
import ExcludesB1
import ExcludesB2
import ExcludesB3
import ExcludesB4
import GeometricReduction
import PieceB1_000
import PieceB1_001
import PieceB1_002
import PieceB1_003
import PieceB1_004
import PieceB1_005
import PieceB1_006
import PieceB1_007
import PieceB1_008
import PieceB1_009
import PieceB1_010
import PieceB1_011
import PieceB1_012
import PieceB1_013
import PieceB1_014
import PieceB1_015
import PieceB1_016
import PieceB1_017
import PieceB1_018
import PieceB1_019
import PieceB1_020
import PieceB1_021
import PieceB1_022
import PieceB1_023
import PieceB1_024
import PieceB1_025
import PieceB1_026
import PieceB1_027
import PieceB1_028
import PieceB1_029
import PieceB1_030
import PieceB1_031
import PieceB1_032
import PieceB1_033
import PieceB1_034
import PieceB1_035
import PieceB1_036
import PieceB1_037
import PieceB1_038
import PieceB1_039
import PieceB1_040
import PieceB1_041
import PieceB1_042
import PieceB1_043
import PieceB1_044
import PieceB1_045
import PieceB1_046
import PieceB1_047
import PieceB1_048
import PieceB1_049
import PieceB1_050
import PieceB1_051
import PieceB1_052
import PieceB1_053
import PieceB1_054
import PieceB1_055
import PieceB1_056
import PieceB1_057
import PieceB1_058
import PieceB1_059
import PieceB1_060
import PieceB1_061
import PieceB1_062
import PieceB1_063
import PieceB1_064
import PieceB2_000
import PieceB2_001
import PieceB2_002
import PieceB2_003
import PieceB2_004
import PieceB2_005
import PieceB2_006
import PieceB2_007
import PieceB2_008
import PieceB2_009
import PieceB2_010
import PieceB2_011
import PieceB2_012
import PieceB2_013
import PieceB2_014
import PieceB2_015
import PieceB2_016
import PieceB2_017
import PieceB2_018
import PieceB2_019
import PieceB2_020
import PieceB2_021
import PieceB2_022
import PieceB2_023
import PieceB2_024
import PieceB2_025
import PieceB2_026
import PieceB2_027
import PieceB2_028
import PieceB2_029
import PieceB2_030
import PieceB2_031
import PieceB2_032
import PieceB2_033
import PieceB2_034
import PieceB2_035
import PieceB2_036
import PieceB2_037
import PieceB2_038
import PieceB2_039
import PieceB2_040
import PieceB2_041
import PieceB2_042
import PieceB2_043
import PieceB2_044
import PieceB2_045
import PieceB2_046
import PieceB2_047
import PieceB2_048
import PieceB2_049
import PieceB2_050
import PieceB2_051
import PieceB2_052
import PieceB2_053
import PieceB2_054
import PieceB2_055
import PieceB2_056
import PieceB2_057
import PieceB2_058
import PieceB2_059
import PieceB2_060
import PieceB2_061
import PieceB2_062
import PieceB2_063
import PieceB2_064
import PieceB2_065
import PieceB2_066
import PieceB2_067
import PieceB2_068
import PieceB2_069
import PieceB3_000
import PieceB3_001
import PieceB3_002
import PieceB3_003
import PieceB3_004
import PieceB3_005
import PieceB3_006
import PieceB3_007
import PieceB3_008
import PieceB3_009
import PieceB3_010
import PieceB3_011
import PieceB3_012
import PieceB3_013
import PieceB3_014
import PieceB3_015
import PieceB3_016
import PieceB3_017
import PieceB3_018
import PieceB3_019
import PieceB3_020
import PieceB3_021
import PieceB3_022
import PieceB3_023
import PieceB3_024
import PieceB3_025
import PieceB3_026
import PieceB3_027
import PieceB3_028
import PieceB3_029
import PieceB3_030
import PieceB3_031
import PieceB3_032
import PieceB3_033
import PieceB3_034
import PieceB3_035
import PieceB3_036
import PieceB3_037
import PieceB3_038
import PieceB3_039
import PieceB3_040
import PieceB3_041
import PieceB3_042
import PieceB3_043
import PieceB3_044
import PieceB3_045
import PieceB3_046
import PieceB3_047
import PieceB3_048
import PieceB3_049
import PieceB3_050
import PieceB3_051
import PieceB3_052
import PieceB3_053
import PieceB3_054
import PieceB3_055
import PieceB3_056
import PieceB3_057
import PieceB3_058
import PieceB3_059
import PieceB3_060
import PieceB3_061
import PieceB3_062
import PieceB3_063
import PieceB3_064
import PieceB3_065
import PieceB3_066
import PieceB3_067
import PieceB3_068
import PieceB3_069
import PieceB3_070
import PieceB3_071
import PieceB3_072
import PieceB3_073
import PieceB3_074
import PieceB3_075
import PieceB3_076
import PieceB3_077
import PieceB3_078
import PieceB3_079
import PieceB3_080
import PieceB3_081
import PieceB3_082
import PieceB3_083
import PieceB3_084
import PieceB3_085
import PieceB3_086
import PieceB3_087
import PieceB3_088
import PieceB4_000
import PieceB4_001
import PieceB4_002
import PieceB4_003
import PieceB4_004
import PieceB4_005
import PieceB4_006
import PieceB4_007
import PieceB4_008
import PieceB4_009
import PieceB4_010
import PieceB4_011
import PieceB4_012
import PieceB4_013
import PieceB4_014
import PieceB4_015
import PieceB4_016
import PieceB4_017
import PieceB4_018
import PieceB4_019
import PieceB4_020
import PieceB4_021
import PieceB4_022
import PieceB4_023
import PieceB4_024
import PieceB4_025
import PieceB4_026
import PieceB4_027
import PieceB4_028
import PieceB4_029
import PieceB4_030
import PieceB4_031
import PieceB4_032
import PieceB4_033
import PieceB4_034
import PieceB4_035
import PieceB4_036
import PieceB4_037
import PieceB4_038
import PieceB4_039
import PieceB4_040
import PieceB4_041
import PieceB4_042
import PieceB4_043
import PieceB4_044
import PieceB4_045
import PieceB4_046
import PieceB4_047
import PieceB4_048
import PieceB4_049
import PieceB4_050
import PieceB4_051
import PieceB4_052
import PieceB4_053
import PieceB4_054
import PieceB4_055
import PieceB4_056
import PieceB4_057
import PieceB4_058
import PieceB4_059
import PieceB4_060
import PieceB4_061
import PieceB4_062
import PieceB4_063
import PieceB4_064
import PieceB4_065
import PieceB4_066
import PieceB4_067
import PieceB4_068
import PieceB4_069
import PieceB4_070
import PieceB4_071
import PieceB4_072
import PieceB4_073
import PieceB4_074
import PieceB4_075
import PieceB4_076
import PieceB4_077
import PieceB4_078
import PieceB4_079
import PieceB4_080
import PieceB4_081
import PieceB4_082
import PieceB4_083
import PieceB4_084
import PieceB4_085
import PieceB4_086
import PieceB4_087
import PieceB4_088
import PieceB4_089
import PieceB4_090
import PieceB4_091
import PieceB4_092
import PieceB4_093
import PieceB4_094
import PieceB4_095
import PieceB4_096
import PieceB4_097
import PieceB4_098
import PieceB4_099
import Rank
import Revisit
import RootB1
import RootB2
import RootB3
import RootB4
import Small1
import Small2
import Small3
import Small4
import Spec
import SphereCells
import Split
import TableB
import TableSmall
import Tree
import Validate
import FccShellReduction
import FccContactEstimate
import FccRingAngles
import FccRingAxes
import FccRingDefs
import FccRingCompletion
import FccFourGaps
import FccExceptionalBounds
import FccNoExceptional
import FccOrdinaryAngles
import FccRingEdges
import FccAllStars
import FccEliminateGap
import FccFindHexagon
import FccRingChoice
import FccRingList
import FccTwoAngles
import FccWithCover
import FccFull
import FccMesh
import FccMeshVolume
import FccMeshBound
import FccMeshExits
import FccMeshConstants
import FccSurfaceGrid
open Fcc
open scoped Classical
#check @Fcc.Point
#check @Fcc.grid
#check @Fcc.lattice
#check @Fcc.separated
#check @Fcc.contacts
#check @Fcc.deficient
#check @Fcc.good
#check @Fcc.hexType
#check @Fcc.missing
#check @Fcc.strain
#check @Fcc.hexCount
#check @Fcc.energy
#check @Fcc.Vec
#check @Fcc.bulk
#check @Fcc.bad
#check @Fcc.chartRadius
#check @Fcc.collar
#check @Fcc.admissible
#check @Fcc.nonemptyClaim
#check @Fcc.excesses
#check @Fcc.finiteClaim
#check @Fcc.ballClaim
#check @Fcc.BasisMap
#check @Fcc.validBasis
#check @Fcc.crystal
#check @Fcc.outgoing
#check @Fcc.periodEnergy
#check @Fcc.periodicClaim
#check @Fcc.coercive
#check @Fcc.mainClaim
#check @Fcc.coerciveClaim
#check @Fcc.OrthogonalMap
#check @Fcc.isRotation
#check @Fcc.star
#check @Fcc.stacking
#check @Fcc.layerPoint
#check @Fcc.barlow
#check @Fcc.layerH
#check @Fcc.layerCount
#check @Fcc.shellTable
#check @Fcc.layerShellClaim
#check @Fcc.fixedPatch
#check @Fcc.patchClaim
#check @Fcc.unitClique
#check @Fcc.unitCell
#check @Fcc.cellClaim
#check @Fcc.FramedSite
#check @Fcc.orbit
#check @Fcc.frameGap
#check @Fcc.frameSystem
#check @Fcc.transportClaim
#check @Fcc.latticePatch
#check @Fcc.innerSite
#check @Fcc.affinePiece
#check @Fcc.interpolates
#check @Fcc.construction
#check @Fcc.ballEstimates
#check @Fcc.chart
#check @Fcc.chartClaim
#check @Fcc.matchesStars
#check @Fcc.overlapClaim
#check @Fcc.centreClaim
#check @Fcc.edgeLength
#check @Fcc.localStrain
#check @Fcc.alignedBounds
#check @Fcc.lengthClaim
#check @Fcc.bondStrainClaim
#check @Fcc.tailClaim
#check @Fcc.spaced
#check @Fcc.packingClaim
#check @Fcc.shellCountClaim
#check @Fcc.latticeSumClaim
#check @Fcc.coreDegree
#check @Fcc.pruningClaim
#check @Fcc.degreeClaim
#check @Fcc.tailCost
#check @Fcc.omittedClaim
#check @Fcc.middleDifference
#check @Fcc.assemblyClaim
#check @Fcc.cancellationClaim
#check @Fcc.ballUnion
#check @Fcc.exposureClaim
#check @Fcc.areaClaim
#check @Fcc.surfaceClaim
#check @Fcc.lowerClaim
#check @Fcc.basisBox
#check @Fcc.boxLossClaim
#check @Fcc.upperClaim
#check @Fcc.Edge
#check @Fcc.unitBond
#check @Fcc.edgeForm
#check @Fcc.longForm
#check @Fcc.represents
#check @Fcc.nearSegment
#check @Fcc.family
#check @Fcc.reconstructionClaim
#check @Fcc.dilationClaim
#check @Fcc.combined
#check @Fcc.sliceClaim
#check @Fcc.flux
#check @Fcc.layerClaim
#check @Fcc.discrepancyClaim
#check @Fcc.actualEdges
#check @Fcc.emitted
#check @Fcc.retained
#check @Fcc.received
#check @Fcc.deepEdge
#check @Fcc.shellBalance
#check @Fcc.bondError
#check @Fcc.stressClaim
#check @Fcc.limitClaim
#check @Fcc.along
#check @Fcc.segmented
#check @Fcc.partitionClaim
#check @Fcc.idealClaim
#check @Fcc.cellCut
#check @Fcc.cutClaim
#check @Fcc.assemblyTarget
#check @Fcc.assemble
#print axioms Fcc.assemble
#check (Fcc.assemble : Fcc.assemblyTarget)
#check @Fcc.dilation
#print axioms Fcc.dilation
#check @Fcc.integrateSlices
#print axioms Fcc.integrateSlices
#check (Fcc.dilation : Fcc.dilationClaim)
#check (Fcc.integrateSlices : Fcc.sliceClaim)
#check @Fcc.lengthEstimate
#print axioms Fcc.lengthEstimate
#check (Fcc.lengthEstimate : Fcc.lengthClaim)
#check @Fcc.twice_norm_sq_grid
#print axioms Fcc.twice_norm_sq_grid
#check @Fcc.norm_sq_nat
#print axioms Fcc.norm_sq_nat
#check @Fcc.shell_finite
#print axioms Fcc.shell_finite
#check @Fcc.shellCount
#print axioms Fcc.shellCount
#check (Fcc.shellCount : Fcc.shellCountClaim)
#check @Fcc.discrepancy
#print axioms Fcc.discrepancy
#check (Fcc.discrepancy : Fcc.discrepancyClaim)
#check @Fcc.layer
#print axioms Fcc.layer
#check (Fcc.layer : Fcc.layerClaim)
#check @Fcc.finiteSymmetries
#print axioms Fcc.finiteSymmetries
#check @Fcc.norm_vec_ge_one
#print axioms Fcc.norm_vec_ge_one
#check @Fcc.hasSum_unitShell
#print axioms Fcc.hasSum_unitShell
#check @Fcc.cancellation
#print axioms Fcc.cancellation
#check (Fcc.cancellation : Fcc.cancellationClaim)
#check @Fcc.integrateSegment
#print axioms Fcc.integrateSegment
#check @Fcc.meanRepresentation
#print axioms Fcc.meanRepresentation
#check @Fcc.pullRepresentation
#print axioms Fcc.pullRepresentation
#check @Fcc.pullEdge
#print axioms Fcc.pullEdge
#check @Fcc.reconstructionOfPartition
#print axioms Fcc.reconstructionOfPartition
#check @Fcc.lowerFromEstimates
#print axioms Fcc.lowerFromEstimates
#check @Fcc.skewBasis
#print axioms Fcc.skewBasis
#check @Fcc.fixedConstraintTests
#print axioms Fcc.fixedConstraintTests
#check @Fcc.partitionClosedIntervals
#print axioms Fcc.partitionClosedIntervals
#check @Fcc.octaInFrame
#print axioms Fcc.octaInFrame
#check @Fcc.pairLength
#print axioms Fcc.pairLength
#check @Fcc.nonlinearBounds
#print axioms Fcc.nonlinearBounds
#check @Fcc.bondStrainOfAlignment
#print axioms Fcc.bondStrainOfAlignment
#check @Fcc.tetraKernel
#print axioms Fcc.tetraKernel
#check @Fcc.octaAxes
#print axioms Fcc.octaAxes
#check @Fcc.octaPairs
#print axioms Fcc.octaPairs
#check @Fcc.cellKernel
#print axioms Fcc.cellKernel
#check @Fcc.variations
#check @Fcc.cellFactor
#print axioms Fcc.cellFactor
#check @Fcc.isCompact_ballUnion
#print axioms Fcc.isCompact_ballUnion
#check @Fcc.frontier_ballUnion
#print axioms Fcc.frontier_ballUnion
#check @Fcc.exposureOfDegree
#print axioms Fcc.exposureOfDegree
#check @Fcc.segmentedOfCover
#print axioms Fcc.segmentedOfCover
#check @Fcc.coerciveOfAssembly
#print axioms Fcc.coerciveOfAssembly
#check @Fcc.cellDirections
#print axioms Fcc.cellDirections
#check @Fcc.surfaceOfArea
#print axioms Fcc.surfaceOfArea
#check @Fcc.assembleFromEstimates
#print axioms Fcc.assembleFromEstimates
#check @Fcc.tailUniform
#print axioms Fcc.tailUniform
#check @Fcc.tailProof
#print axioms Fcc.tailProof
#check (Fcc.tailProof : Fcc.tailClaim)
#check @Fcc.packingProof
#print axioms Fcc.packingProof
#check (Fcc.packingProof : Fcc.packingClaim)
#check @Fcc.meshPoint
#check @Fcc.gridNodes
#check @Fcc.meshPoint_injective
#print axioms Fcc.meshPoint_injective
#check @Fcc.meshPoint_add
#print axioms Fcc.meshPoint_add
#check @Fcc.meshPoint_sub
#print axioms Fcc.meshPoint_sub
#check @Fcc.mesh_lattice_iff
#print axioms Fcc.mesh_lattice_iff
#check @Fcc.lattice_nodes
#print axioms Fcc.lattice_nodes
#check @Fcc.sub_mem_lattice
#print axioms Fcc.sub_mem_lattice
#check @Fcc.add_mem_lattice
#print axioms Fcc.add_mem_lattice
#check @Fcc.nodeDistance
#print axioms Fcc.nodeDistance
#check @Fcc.nodeWeight
#check @Fcc.nodeWeight_nonneg
#print axioms Fcc.nodeWeight_nonneg
#check @Fcc.gridReduced
#print axioms Fcc.gridReduced
#check @Fcc.latticeSpaced
#print axioms Fcc.latticeSpaced
#check @Fcc.latticeSumOfTail
#print axioms Fcc.latticeSumOfTail
#check @Fcc.reducedDist
#check @Fcc.reducedUnique
#print axioms Fcc.reducedUnique
#check @Fcc.tightFace
#check @Fcc.tightIndependent
#print axioms Fcc.tightIndependent
#check @Fcc.tightOverlap
#print axioms Fcc.tightOverlap
#check @Fcc.fullSimplex
#check @Fcc.vertexBasis
#check @Fcc.simplexMap
#check @Fcc.simplexSlope
#check @Fcc.simplexVertex
#print axioms Fcc.simplexVertex
#check @Fcc.simplexDiff
#print axioms Fcc.simplexDiff
#check @Fcc.simplexAffine
#print axioms Fcc.simplexAffine
#check @Fcc.simplexGradient
#print axioms Fcc.simplexGradient
#check @Fcc.affineOnHull
#print axioms Fcc.affineOnHull
#check @Fcc.sumSqFour
#print axioms Fcc.sumSqFour
#check @Fcc.halfGrid
#print axioms Fcc.halfGrid
#check @Fcc.doubleLattice
#print axioms Fcc.doubleLattice
#check @Fcc.nearestOutside
#print axioms Fcc.nearestOutside
#check @Fcc.oddNodeAdd
#print axioms Fcc.oddNodeAdd
#check @Fcc.sixAround
#print axioms Fcc.sixAround
#check @Fcc.around
#check @Fcc.crossCell
#check @Fcc.crossSpec
#print axioms Fcc.crossSpec
#check @Fcc.crossMean
#print axioms Fcc.crossMean
#check @Fcc.crossUnit
#print axioms Fcc.crossUnit
#check @Fcc.energy_insert
#print axioms Fcc.energy_insert
#check @Fcc.pruningOfEstimates
#print axioms Fcc.pruningOfEstimates
#check @Fcc.latticeSumProof
#print axioms Fcc.latticeSumProof
#check @Fcc.pruningProof
#print axioms Fcc.pruningProof
#check (Fcc.latticeSumProof : Fcc.latticeSumClaim)
#check (Fcc.pruningProof : Fcc.pruningClaim)
#check @Fcc.boxPoint
#check @Fcc.boxPoint_injective
#print axioms Fcc.boxPoint_injective
#check @Fcc.boxPoint_add
#print axioms Fcc.boxPoint_add
#check @Fcc.boxPoint_mem
#print axioms Fcc.boxPoint_mem
#check @Fcc.exists_boxPoint
#print axioms Fcc.exists_boxPoint
#check @Fcc.basisBox_mono
#print axioms Fcc.basisBox_mono
#check @Fcc.boxPoint_length
#print axioms Fcc.boxPoint_length
#check @Fcc.boxLossProof
#print axioms Fcc.boxLossProof
#check (Fcc.boxLossProof : Fcc.boxLossClaim)
#check @Fcc.classifyCross
#print axioms Fcc.classifyCross
#check @Fcc.meshSimplex
#check @Fcc.meshFull
#print axioms Fcc.meshFull
#check @Fcc.nodeField
#check @Fcc.meshMap
#check @Fcc.meshOn
#print axioms Fcc.meshOn
#check @Fcc.meshValue
#print axioms Fcc.meshValue
#check @Fcc.tetraSimplex
#print axioms Fcc.tetraSimplex
#check @Fcc.crossSimplex
#print axioms Fcc.crossSimplex
#check @Fcc.meshAffine
#print axioms Fcc.meshAffine
#check @Fcc.meshAtSites
#print axioms Fcc.meshAtSites
#check @Fcc.meshInterpolation
#print axioms Fcc.meshInterpolation
#check @Fcc.brickPoint
#check @Fcc.brickSite
#print axioms Fcc.brickSite
#check @Fcc.brickDist
#print axioms Fcc.brickDist
#check @Fcc.inBrick
#check @Fcc.findBrick
#print axioms Fcc.findBrick
#check @Fcc.brickHull
#print axioms Fcc.brickHull
#check @Fcc.cornerValue
#check @Fcc.cornerPair
#check @Fcc.cornerSimplex
#print axioms Fcc.cornerSimplex
#check @Fcc.meshCover
#print axioms Fcc.meshCover
#check @Fcc.meshPair
#print axioms Fcc.meshPair
#check @Fcc.meshDiameter
#print axioms Fcc.meshDiameter
#check @Fcc.adjacentCentre
#print axioms Fcc.adjacentCentre
#check @Fcc.meshAnchor
#print axioms Fcc.meshAnchor
#check @Fcc.meshParent
#print axioms Fcc.meshParent
#check @Fcc.parentDiameter
#print axioms Fcc.parentDiameter
#check @Fcc.parentNear
#print axioms Fcc.parentNear
#check @Fcc.chordBound
#check @Fcc.simplexChord
#print axioms Fcc.simplexChord
#check @Fcc.shifted
#check @Fcc.sub_site_iff
#print axioms Fcc.sub_site_iff
#check @Fcc.shiftedMesh
#print axioms Fcc.shiftedMesh
#check @Fcc.shiftedHull
#print axioms Fcc.shiftedHull
#check @Fcc.meshRebase
#print axioms Fcc.meshRebase
#check @Fcc.gridFinite
#print axioms Fcc.gridFinite
#check @Fcc.uniformChord
#print axioms Fcc.uniformChord
#check @Fcc.visit
#check @Fcc.segmentFraction
#print axioms Fcc.segmentFraction
#check @Fcc.meshVisits
#print axioms Fcc.meshVisits
#check @Fcc.partitionProof
#print axioms Fcc.partitionProof
#check @Fcc.reconstructionProof
#print axioms Fcc.reconstructionProof
#check (Fcc.partitionProof : Fcc.partitionClaim)
#check (Fcc.reconstructionProof : Fcc.reconstructionClaim)
#check @Fcc.nonemptyProof
#print axioms Fcc.nonemptyProof
#check (Fcc.nonemptyProof : Fcc.nonemptyClaim)
#check @Fcc.hasSum_missingOutgoing
#print axioms Fcc.hasSum_missingOutgoing
#check @Fcc.upperProof
#print axioms Fcc.upperProof
#check (Fcc.upperProof : Fcc.upperClaim)
#check @Fcc.assembleAfterUpper
#print axioms Fcc.assembleAfterUpper
#check @Fcc.idealTransitive
#print axioms Fcc.idealTransitive
#check @Fcc.idealSupported
#print axioms Fcc.idealSupported
#check @Fcc.idealProof
#print axioms Fcc.idealProof
#check (Fcc.idealProof : Fcc.idealClaim)
#check @Fcc.grid_add
#print axioms Fcc.grid_add
#check @Fcc.grid_sub
#print axioms Fcc.grid_sub
#check @Fcc.periodIndexBox
#check @Fcc.periodIndexBox_card
#print axioms Fcc.periodIndexBox_card
#check @Fcc.cellCut_image
#print axioms Fcc.cellCut_image
#check @Fcc.cellCut_injOn
#print axioms Fcc.cellCut_injOn
#check @Fcc.cellCut_subset
#print axioms Fcc.cellCut_subset
#check @Fcc.crystal_sub_period
#print axioms Fcc.crystal_sub_period
#check @Fcc.outgoingSummable
#print axioms Fcc.outgoingSummable
#check @Fcc.periodInterior
#check @Fcc.periodInterior_card
#print axioms Fcc.periodInterior_card
#check @Fcc.periodInterior_shift
#print axioms Fcc.periodInterior_shift
#check @Fcc.tendsto_interior_fraction
#print axioms Fcc.tendsto_interior_fraction
#check @Fcc.periodFraction
#check @Fcc.tendsto_periodFraction
#print axioms Fcc.tendsto_periodFraction
#check @Fcc.cellCut_card
#print axioms Fcc.cellCut_card
#check @Fcc.cellCut_limit
#print axioms Fcc.cellCut_limit
#check @Fcc.cutProof
#print axioms Fcc.cutProof
#check (Fcc.cutProof : Fcc.cutClaim)
#check @Fcc.ballCut_finite
#print axioms Fcc.ballCut_finite
#check @Fcc.ballOfSummable
#print axioms Fcc.ballOfSummable
#check @Fcc.degreeOfKissing
#print axioms Fcc.degreeOfKissing
#check @Fcc.spaced_of_separated
#print axioms Fcc.spaced_of_separated
#check @Fcc.sitesNearSet
#print axioms Fcc.sitesNearSet
#check @Fcc.deficient_subset_bad
#print axioms Fcc.deficient_subset_bad
#check @Fcc.depth_le_dist
#print axioms Fcc.depth_le_dist
#check @Fcc.collarNear
#print axioms Fcc.collarNear
#check @Fcc.chart_mono
#print axioms Fcc.chart_mono
#check @Fcc.cubic_near_active
#print axioms Fcc.cubic_near_active
#check @Fcc.centreOfChart
#print axioms Fcc.centreOfChart
#check @Fcc.layerShellProof
#print axioms Fcc.layerShellProof
#check (Fcc.layerShellProof : Fcc.layerShellClaim)
#check @Fcc.strain_nonneg
#print axioms Fcc.strain_nonneg
#check @Fcc.localStrainSum
#print axioms Fcc.localStrainSum
#check @Fcc.slope_increment
#print axioms Fcc.slope_increment
#check @Fcc.absTaylor
#print axioms Fcc.absTaylor
#check @Fcc.admissibleTaylor
#print axioms Fcc.admissibleTaylor
#check @Fcc.omittedOfDegree
#print axioms Fcc.omittedOfDegree
#check @Fcc.shell_window
#print axioms Fcc.shell_window
#check @Fcc.shell_taylor
#print axioms Fcc.shell_taylor
#check @Fcc.shellSlope
#print axioms Fcc.shellSlope
#check @Fcc.shellError
#print axioms Fcc.shellError
#check @Fcc.finiteShellSums
#print axioms Fcc.finiteShellSums
#check @Fcc.sumRetained
#print axioms Fcc.sumRetained
#check @Fcc.periodCost
#check @Fcc.periodCost_nonneg
#print axioms Fcc.periodCost_nonneg
#check @Fcc.quietSite
#check @Fcc.periodControl
#check @Fcc.periodControlOfCoercive
#print axioms Fcc.periodControlOfCoercive
#check @Fcc.bulk_le_period
#print axioms Fcc.bulk_le_period
#check @Fcc.quietCopies
#check @Fcc.quiet_translate
#print axioms Fcc.quiet_translate
#check @Fcc.quietCopies_spaced
#print axioms Fcc.quietCopies_spaced
#check @Fcc.quiet_exact_patch
#print axioms Fcc.quiet_exact_patch
#check @Fcc.quiet_rigid
#print axioms Fcc.quiet_rigid
#check @Fcc.period_of_rigid
#print axioms Fcc.period_of_rigid
#check @Fcc.limitOfCoercive
#print axioms Fcc.limitOfCoercive
#check @Fcc.mainOfCoercive
#print axioms Fcc.mainOfCoercive
#check @Fcc.mainOfGeometryAndAssembly
#print axioms Fcc.mainOfGeometryAndAssembly
#check @Fcc.chartRadiusError
#print axioms Fcc.chartRadiusError
#check @Fcc.retainedTaylor
#print axioms Fcc.retainedTaylor
#check @Fcc.unit_step
#print axioms Fcc.unit_step
#check @Fcc.lattice_word
#print axioms Fcc.lattice_word
#check @Fcc.inner_of_margin
#print axioms Fcc.inner_of_margin
#check @Fcc.patchTransition
#print axioms Fcc.patchTransition
#check @Fcc.emitted_abs_le
#print axioms Fcc.emitted_abs_le
#check @Fcc.nearSegment_norm
#print axioms Fcc.nearSegment_norm
#check @Fcc.nearSegment_image
#print axioms Fcc.nearSegment_image
#check @Fcc.boundaryOfInterior
#print axioms Fcc.boundaryOfInterior
#check @Fcc.emitted_transition
#print axioms Fcc.emitted_transition
#check @Fcc.sumAcrossPatch
#print axioms Fcc.sumAcrossPatch
#check @Fcc.idealRootNear
#print axioms Fcc.idealRootNear
#check @Fcc.actualRootNear
#print axioms Fcc.actualRootNear
#check @Fcc.radius_lower
#print axioms Fcc.radius_lower
#check @Fcc.interiorOfOverlap
#print axioms Fcc.interiorOfOverlap
#check @Fcc.overlapBasis
#check @Fcc.overlapBasis_unit
#print axioms Fcc.overlapBasis_unit
#check @Fcc.overlapBasis_dist
#print axioms Fcc.overlapBasis_dist
#check @Fcc.overlapIntegral
#print axioms Fcc.overlapIntegral
#check @Fcc.overlapSymmetry
#print axioms Fcc.overlapSymmetry
#check @Fcc.overlapGram
#print axioms Fcc.overlapGram
#check @Fcc.overlapProof
#print axioms Fcc.overlapProof
#check (Fcc.overlapProof : Fcc.overlapClaim)
#check @Fcc.good_antitone
#print axioms Fcc.good_antitone
#check @Fcc.bad_mono
#print axioms Fcc.bad_mono
#check @Fcc.chartsAbove
#print axioms Fcc.chartsAbove
#check @Fcc.family_mono
#print axioms Fcc.family_mono
#check @Fcc.stressOn
#check @Fcc.stressAbove
#print axioms Fcc.stressAbove
#check @Fcc.stressOfChart
#print axioms Fcc.stressOfChart
#check @Fcc.lowerOfDegree
#print axioms Fcc.lowerOfDegree
#check @Fcc.contactChange
#check @Fcc.change_pair
#print axioms Fcc.change_pair
#check @Fcc.abs_change
#print axioms Fcc.abs_change
#check @Fcc.orderedChanges
#print axioms Fcc.orderedChanges
#check @Fcc.mapsToEdge
#print axioms Fcc.mapsToEdge
#check @Fcc.emit_sum
#print axioms Fcc.emit_sum
#check @Fcc.linearTerm
#check @Fcc.linear_shell
#print axioms Fcc.linear_shell
#check @Fcc.slopeLoss
#check @Fcc.shellLoss
#print axioms Fcc.shellLoss
#check @Fcc.totalLoss
#print axioms Fcc.totalLoss
#check @Fcc.shellsTo
#check @Fcc.shellsTo_spec
#print axioms Fcc.shellsTo_spec
#check @Fcc.slope_limit
#print axioms Fcc.slope_limit
#check @Fcc.eventually_retained
#print axioms Fcc.eventually_retained
#check @Fcc.energyRows
#print axioms Fcc.energyRows
#check @Fcc.energyOfStress
#print axioms Fcc.energyOfStress
#check @Fcc.middlePatch
#print axioms Fcc.middlePatch
#check @Fcc.collarOfPatch
#print axioms Fcc.collarOfPatch
#check @Fcc.assemblyOfGeometry
#print axioms Fcc.assemblyOfGeometry
#check @Fcc.mainOfGeometry
#print axioms Fcc.mainOfGeometry
#check @Fcc.mainOfAlignment
#print axioms Fcc.mainOfAlignment
#check @Fcc.meanAt
#check @Fcc.centred_zero
#print axioms Fcc.centred_zero
#check @Fcc.meanComparison
#print axioms Fcc.meanComparison
#check @Fcc.squareFit
#check @Fcc.estimatesOfFit
#print axioms Fcc.estimatesOfFit
#check @Fcc.distortionOfFit
#print axioms Fcc.distortionOfFit
#check @Fcc.leastRotation
#print axioms Fcc.leastRotation
#check @Fcc.uniformCellVariation
#print axioms Fcc.uniformCellVariation
#check @Fcc.cellProof
#print axioms Fcc.cellProof
#check (Fcc.cellProof : Fcc.cellClaim)
#check @Fcc.frameGap_unit
#print axioms Fcc.frameGap_unit
#check @Fcc.orbit_eq_of_gap_lt_one
#print axioms Fcc.orbit_eq_of_gap_lt_one
#check @Fcc.ready
#check @Fcc.ready_step
#print axioms Fcc.ready_step
#check @Fcc.transportOfFrames
#print axioms Fcc.transportOfFrames
#check @Fcc.siteLift
#check @Fcc.orbit_self
#print axioms Fcc.orbit_self
#check @Fcc.rotation_trans
#print axioms Fcc.rotation_trans
#check @Fcc.orbit_rotation
#print axioms Fcc.orbit_rotation
#check @Fcc.cell_steps
#print axioms Fcc.cell_steps
#check @Fcc.siteMotion
#print axioms Fcc.siteMotion
#check @Fcc.centre_mem
#print axioms Fcc.centre_mem
#check @Fcc.sitesOfTransport
#print axioms Fcc.sitesOfTransport
#check @Fcc.latticeStarCard
#print axioms Fcc.latticeStarCard
#check @Fcc.chartOfConstruction
#print axioms Fcc.chartOfConstruction
#check @Fcc.construction_mono
#print axioms Fcc.construction_mono
#check @Fcc.chartOfSquareFit
#print axioms Fcc.chartOfSquareFit
#check @Fcc.meshSlopeBound
#print axioms Fcc.meshSlopeBound
#check @Fcc.patchParent
#print axioms Fcc.patchParent
#check @Fcc.meshVertexError
#print axioms Fcc.meshVertexError
#check @Fcc.finiteMeshCover
#print axioms Fcc.finiteMeshCover
#check @Fcc.meshContinuousOn
#print axioms Fcc.meshContinuousOn
#check @Fcc.ae_meshInterior
#print axioms Fcc.ae_meshInterior
#check @Fcc.meshGradientControl
#print axioms Fcc.meshGradientControl
#check @Fcc.meshConstruction
#print axioms Fcc.meshConstruction
#check @Fcc.describes
#check @Fcc.framesOfCommon
#print axioms Fcc.framesOfCommon
#check @Fcc.frameSystemOfDescriptions
#print axioms Fcc.frameSystemOfDescriptions
#check @Fcc.constructionOfTransport
#print axioms Fcc.constructionOfTransport
#check @Fcc.pivot
#check @Fcc.edgeBall
#print axioms Fcc.edgeBall
#check @Fcc.typeForm
#check @Fcc.typeDist
#print axioms Fcc.typeDist
#check @Fcc.typeVertical
#print axioms Fcc.typeVertical
#check @Fcc.barlowGap
#print axioms Fcc.barlowGap
#check @Fcc.typeBox
#print axioms Fcc.typeBox
#check @Fcc.typePos
#check @Fcc.typeInj
#print axioms Fcc.typeInj
#check @Fcc.barlowStarCard
#print axioms Fcc.barlowStarCard
#check @Fcc.hexTypeLayer
#print axioms Fcc.hexTypeLayer
#check @Fcc.cubicVertex
#check @Fcc.cubicVertexGram
#print axioms Fcc.cubicVertexGram
#check @Fcc.cubicIsometry
#print axioms Fcc.cubicIsometry
#check @Fcc.cubicStars
#print axioms Fcc.cubicStars
#check @Fcc.transportOfPatch
#print axioms Fcc.transportOfPatch
#check @Fcc.rawPatch
#check @Fcc.rawPatchClaim
#check @Fcc.upgradeClaim
#check @Fcc.rawPatch.mono
#print axioms Fcc.rawPatch.mono
#check @Fcc.rawPatch.stars
#print axioms Fcc.rawPatch.stars
#check @Fcc.rawPatch.middle
#print axioms Fcc.rawPatch.middle
#check @Fcc.badCard
#print axioms Fcc.badCard
#check @Fcc.patchOfMatching
#print axioms Fcc.patchOfMatching
#check @Fcc.constructionPiece
#print axioms Fcc.constructionPiece
#check @Fcc.constructionMesh
#print axioms Fcc.constructionMesh
#check @Fcc.residual
#check @Fcc.gradCost
#check @Fcc.traceBalls
#print axioms Fcc.traceBalls
#check @Fcc.traceWord
#print axioms Fcc.traceWord
#check @Fcc.traceShort
#print axioms Fcc.traceShort
#check @Fcc.bondStrainOfGradient
#print axioms Fcc.bondStrainOfGradient
#check @Fcc.strainMajorant
#print axioms Fcc.strainMajorant
#check @Fcc.parentGradient
#print axioms Fcc.parentGradient
#check @Fcc.defectEstimate
#print axioms Fcc.defectEstimate
#check @Fcc.finitePieces
#check @Fcc.geometricRigidity
#check @Fcc.ballPoincare
#check @Fcc.piecesOnBall
#print axioms Fcc.piecesOnBall
#check @Fcc.strainOfRigidity
#print axioms Fcc.strainOfRigidity
#check @Fcc.chartsOfRigidity
#print axioms Fcc.chartsOfRigidity
#check @Fcc.mainOfRigidity
#print axioms Fcc.mainOfRigidity
#check @Fcc.seeded
#check @Fcc.growClosed
#check @Fcc.rawPatchOfClassification
#print axioms Fcc.rawPatchOfClassification
#check @Fcc.seededBall
#print axioms Fcc.seededBall
#check @Fcc.triangleBound
#check @Fcc.fitsWithin
#check @Fcc.domainBound
#print axioms Fcc.domainBound
#check @Fcc.stableFit
#print axioms Fcc.stableFit
#check @Fcc.upgradeOfGrowth
#print axioms Fcc.upgradeOfGrowth
#check @Fcc.triangleStability
#print axioms Fcc.triangleStability
#check @Fcc.starGrow
#print axioms Fcc.starGrow
#check @Fcc.seedCell
#print axioms Fcc.seedCell
#check @Fcc.Goel.E3
#check @Fcc.Goel.Z3
#check @Fcc.Goel.pos
#check @Fcc.Goel.Hex
#check @Fcc.Goel.Cap
#check @Fcc.Goel.Star
#check @Fcc.Goel.starF
#check @Fcc.Goel.starH
#check @Fcc.Goel.starOf
#check @Fcc.Goel.Hales12
#check @Fcc.Goel.N
#check @Fcc.Goel.B
#check @Fcc.Goel.Adj
#check @Fcc.Goel.Site
#check @Fcc.Goel.Bar
#check @Fcc.Goel.pos_zero_apply
#print axioms Fcc.Goel.pos_zero_apply
#check @Fcc.Goel.pos_one_apply
#print axioms Fcc.Goel.pos_one_apply
#check @Fcc.Goel.pos_two_apply
#print axioms Fcc.Goel.pos_two_apply
#check @Fcc.Goel.ext_three
#print axioms Fcc.Goel.ext_three
#check @Fcc.Goel.pos_add
#print axioms Fcc.Goel.pos_add
#check @Fcc.Goel.posHom
#check @Fcc.Goel.posHom_apply
#print axioms Fcc.Goel.posHom_apply
#check @Fcc.Goel.pos_zero
#print axioms Fcc.Goel.pos_zero
#check @Fcc.Goel.pos_neg
#print axioms Fcc.Goel.pos_neg
#check @Fcc.Goel.pos_sub
#print axioms Fcc.Goel.pos_sub
#check @Fcc.Goel.sq_sqrt_three
#print axioms Fcc.Goel.sq_sqrt_three
#check @Fcc.Goel.sq_sqrt_two_thirds
#print axioms Fcc.Goel.sq_sqrt_two_thirds
#check @Fcc.Goel.sqrt_two_thirds_pos
#print axioms Fcc.Goel.sqrt_two_thirds_pos
#check @Fcc.Goel.inner_three
#print axioms Fcc.Goel.inner_three
#check @Fcc.Goel.norm_sq_three
#print axioms Fcc.Goel.norm_sq_three
#check @Fcc.Goel.inner_pos
#print axioms Fcc.Goel.inner_pos
#check @Fcc.Goel.B_self
#print axioms Fcc.Goel.B_self
#check @Fcc.Goel.norm_pos
#print axioms Fcc.Goel.norm_pos
#check @Fcc.Goel.N_neg
#print axioms Fcc.Goel.N_neg
#check @Fcc.Goel.N_eq_zero
#print axioms Fcc.Goel.N_eq_zero
#check @Fcc.Goel.pos_inj
#print axioms Fcc.Goel.pos_inj
#check @Fcc.Goel.dist_pos
#print axioms Fcc.Goel.dist_pos
#check @Fcc.Goel.norm_pos_eq
#print axioms Fcc.Goel.norm_pos_eq
#check @Fcc.Goel.norm_pos_eq_one
#print axioms Fcc.Goel.norm_pos_eq_one
#check @Fcc.Goel.exists_eq_val_add
#print axioms Fcc.Goel.exists_eq_val_add
#check @Fcc.Goel.cast_three_mul_add
#print axioms Fcc.Goel.cast_three_mul_add
#check @Fcc.Goel.cast_val_add
#print axioms Fcc.Goel.cast_val_add
#check @Fcc.Goel.double_cap
#print axioms Fcc.Goel.double_cap
#check @Fcc.Goel.hex_eq
#print axioms Fcc.Goel.hex_eq
#check @Fcc.Goel.card_star
#print axioms Fcc.Goel.card_star
#check @Fcc.Goel.star_antipode
#print axioms Fcc.Goel.star_antipode
#check @Fcc.Goel.starF_neg
#print axioms Fcc.Goel.starF_neg
#check @Fcc.Goel.site_add_iff
#print axioms Fcc.Goel.site_add_iff
#check @Fcc.Goel.rebase_adj
#print axioms Fcc.Goel.rebase_adj
#check @Fcc.Goel.rebase_site
#print axioms Fcc.Goel.rebase_site
#check @Fcc.Goel.rebase
#print axioms Fcc.Goel.rebase
#check @Fcc.Goel.inner_le_half
#print axioms Fcc.Goel.inner_le_half
#check @Fcc.Goel.InHex
#check @Fcc.Goel.hex_norm
#print axioms Fcc.Goel.hex_norm
#check @Fcc.Goel.inHex_of_dist
#print axioms Fcc.Goel.inHex_of_dist
#check @Fcc.Goel.hexagon_sq
#print axioms Fcc.Goel.hexagon_sq
#check @Fcc.Goel.hexagon_corner
#print axioms Fcc.Goel.hexagon_corner
#check @Fcc.Goel.sqrt_three_mul_sq
#print axioms Fcc.Goel.sqrt_three_mul_sq
#check @Fcc.Goel.planar_le
#print axioms Fcc.Goel.planar_le
#check @Fcc.Goel.height_ge
#print axioms Fcc.Goel.height_ge
#check @Fcc.Goel.corner_point
#print axioms Fcc.Goel.corner_point
#check @Fcc.Goel.height_mul
#print axioms Fcc.Goel.height_mul
#check @Fcc.Goel.side
#check @Fcc.Goel.cap_triple
#print axioms Fcc.Goel.cap_triple
#check @Fcc.Goel.side_inHex
#print axioms Fcc.Goel.side_inHex
#check @Fcc.Goel.side_pair
#print axioms Fcc.Goel.side_pair
#check @Fcc.Goel.side_encard_le
#print axioms Fcc.Goel.side_encard_le
#check @Fcc.Goel.side_three
#print axioms Fcc.Goel.side_three
#check @Fcc.Goel.star_of_hex
#print axioms Fcc.Goel.star_of_hex
#check @Fcc.Goel.StarsFH
#check @Fcc.Goel.starOf_norm
#print axioms Fcc.Goel.starOf_norm
#check @Fcc.Goel.starOf_separated
#print axioms Fcc.Goel.starOf_separated
#check @Fcc.Goel.encard_star
#print axioms Fcc.Goel.encard_star
#check @Fcc.Goel.starOf_encard
#print axioms Fcc.Goel.starOf_encard
#check @Fcc.Goel.star_standard
#print axioms Fcc.Goel.star_standard
#check @Fcc.Goel.view
#check @Fcc.Goel.mem_view
#print axioms Fcc.Goel.mem_view
#check @Fcc.Goel.starOf_view
#print axioms Fcc.Goel.starOf_view
#check @Fcc.Goel.view_separated
#print axioms Fcc.Goel.view_separated
#check @Fcc.Goel.view_stars
#print axioms Fcc.Goel.view_stars
#check @Fcc.Goel.hexagon_in_star
#print axioms Fcc.Goel.hexagon_in_star
#check @Fcc.Goel.neighbour_hexagonal
#print axioms Fcc.Goel.neighbour_hexagonal
#check @Fcc.Goel.neighbour_basal
#print axioms Fcc.Goel.neighbour_basal
#check @Fcc.Goel.cap_sub_star
#print axioms Fcc.Goel.cap_sub_star
#check @Fcc.Goel.cap_unique
#print axioms Fcc.Goel.cap_unique
#check @Fcc.Goel.mem_starOf
#print axioms Fcc.Goel.mem_starOf
#check @Fcc.Goel.mem_starOf_add
#print axioms Fcc.Goel.mem_starOf_add
#check @Fcc.Goel.inner_half
#print axioms Fcc.Goel.inner_half
#check @Fcc.Goel.cap_norm
#print axioms Fcc.Goel.cap_norm
#check @Fcc.Goel.hexagonal_step
#print axioms Fcc.Goel.hexagonal_step
#check @Fcc.Goel.cubic_step
#print axioms Fcc.Goel.cubic_step
#check @Fcc.Goel.lattice_induction
#print axioms Fcc.Goel.lattice_induction
#check @Fcc.Goel.full_layer
#print axioms Fcc.Goel.full_layer
#check @Fcc.Goel.bar_near
#print axioms Fcc.Goel.bar_near
#check @Fcc.Goel.eq_bar_of_subset
#print axioms Fcc.Goel.eq_bar_of_subset
#check @Fcc.Goel.HasLayer
#check @Fcc.Goel.hex_planar
#print axioms Fcc.Goel.hex_planar
#check @Fcc.Goel.hex_shift
#print axioms Fcc.Goel.hex_shift
#check @Fcc.Goel.HasLayer.hex
#print axioms Fcc.Goel.HasLayer.hex
#check @Fcc.Goel.caps_clash
#print axioms Fcc.Goel.caps_clash
#check @Fcc.Goel.cap_mem_star
#print axioms Fcc.Goel.cap_mem_star
#check @Fcc.Goel.HasLayer.step
#print axioms Fcc.Goel.HasLayer.step
#check @Fcc.Goel.layers_adj
#print axioms Fcc.Goel.layers_adj
#check @Fcc.Goel.bar_of_layer
#print axioms Fcc.Goel.bar_of_layer
#check @Fcc.Goel.barlow_of_stars
#print axioms Fcc.Goel.barlow_of_stars
#check @Fcc.sameLayers
#print axioms Fcc.sameLayers
#check @Fcc.classifiedOfHales
#print axioms Fcc.classifiedOfHales
#check @Fcc.upgradeProof
#print axioms Fcc.upgradeProof
#check @Fcc.patchOfPacking
#print axioms Fcc.patchOfPacking
#check @Fcc.mainOfFourInputs
#print axioms Fcc.mainOfFourInputs
#check (Fcc.upgradeProof : Fcc.upgradeClaim)
#check @Fcc.lineSlice
#print axioms Fcc.lineSlice
#check @Fcc.absTaylorHalf
#print axioms Fcc.absTaylorHalf
#check @Fcc.gapUpper
#print axioms Fcc.gapUpper
#check @Fcc.necessaryWidth
#print axioms Fcc.necessaryWidth
#check @Fcc.lineAverageBound
#print axioms Fcc.lineAverageBound
#check @Fcc.slopeCover
#check @Fcc.finiteDescriptions
#print axioms Fcc.finiteDescriptions
#check @Fcc.slopeData
#print axioms Fcc.slopeData
#check @Fcc.lineEnergy
#print axioms Fcc.lineEnergy
#check @Fcc.displacementBound
#print axioms Fcc.displacementBound
#check @Fcc.poincareProof
#print axioms Fcc.poincareProof
#check @Fcc.mainOfThreeInputs
#print axioms Fcc.mainOfThreeInputs
#check @Fcc.axialSite
#check @Fcc.axialLower
#check @Fcc.axialUpper
#check @Fcc.axial_lattice
#print axioms Fcc.axial_lattice
#check @Fcc.axial_coord
#print axioms Fcc.axial_coord
#check @Fcc.axial_norm
#print axioms Fcc.axial_norm
#check @Fcc.axialLowerProof
#print axioms Fcc.axialLowerProof
#check @Fcc.axialUpperProof
#print axioms Fcc.axialUpperProof
#check @Fcc.axialOptimal
#print axioms Fcc.axialOptimal
#check @Kissing3D.E3
#check @Kissing3D.HardCore
#check @Kissing3D.neighbors
#check @Kissing3D.contactCount
#check @Kissing3D.KissingBound3
#check @Kissing3D.card_neighbors_le_twelve
#print axioms Kissing3D.card_neighbors_le_twelve
#check @Kissing3D.contactCount_le
#print axioms Kissing3D.contactCount_le
#check @Kissing3D.dot3
#check @Kissing3D.moment
#check @Kissing3D.pd_one
#print axioms Kissing3D.pd_one
#check @Kissing3D.sq_sum_eq_moment
#print axioms Kissing3D.sq_sum_eq_moment
#check @Kissing3D.trace_moment
#print axioms Kissing3D.trace_moment
#check @Kissing3D.pd_two
#print axioms Kissing3D.pd_two
#check @Kissing3D.moment3
#check @Kissing3D.vsum
#check @Kissing3D.cube_sum_eq_moment3
#print axioms Kissing3D.cube_sum_eq_moment3
#check @Kissing3D.contract_moment3
#print axioms Kissing3D.contract_moment3
#check @Kissing3D.sum_eq_vsum
#print axioms Kissing3D.sum_eq_vsum
#check @Kissing3D.moment3_perm
#print axioms Kissing3D.moment3_perm
#check @Kissing3D.pd_three
#print axioms Kissing3D.pd_three
#check @Kissing3D.pow2_sum_eq
#print axioms Kissing3D.pow2_sum_eq
#check @Kissing3D.pow3_sum_eq
#print axioms Kissing3D.pow3_sum_eq
#check @Kissing3D.contract3_0
#print axioms Kissing3D.contract3_0
#check @Kissing3D.contract3_1
#print axioms Kissing3D.contract3_1
#check @Kissing3D.contract3_2
#print axioms Kissing3D.contract3_2
#check @Kissing3D.moment4
#check @Kissing3D.pow4_sum_eq
#print axioms Kissing3D.pow4_sum_eq
#check @Kissing3D.contract4_0
#print axioms Kissing3D.contract4_0
#check @Kissing3D.contract4_1
#print axioms Kissing3D.contract4_1
#check @Kissing3D.contract4_2
#print axioms Kissing3D.contract4_2
#check @Kissing3D.contract4_3
#print axioms Kissing3D.contract4_3
#check @Kissing3D.contract4_4
#print axioms Kissing3D.contract4_4
#check @Kissing3D.contract4_5
#print axioms Kissing3D.contract4_5
#check @Kissing3D.pd_four
#print axioms Kissing3D.pd_four
#check @Kissing3D.moment5
#check @Kissing3D.pow5_sum_eq
#print axioms Kissing3D.pow5_sum_eq
#check @Kissing3D.contract5_0
#print axioms Kissing3D.contract5_0
#check @Kissing3D.contract5_1
#print axioms Kissing3D.contract5_1
#check @Kissing3D.contract5_2
#print axioms Kissing3D.contract5_2
#check @Kissing3D.contract5_3
#print axioms Kissing3D.contract5_3
#check @Kissing3D.contract5_4
#print axioms Kissing3D.contract5_4
#check @Kissing3D.contract5_5
#print axioms Kissing3D.contract5_5
#check @Kissing3D.contract5_6
#print axioms Kissing3D.contract5_6
#check @Kissing3D.contract5_7
#print axioms Kissing3D.contract5_7
#check @Kissing3D.contract5_8
#print axioms Kissing3D.contract5_8
#check @Kissing3D.contract5_9
#print axioms Kissing3D.contract5_9
#check @Kissing3D.pd_five
#print axioms Kissing3D.pd_five
#check @Kissing3D.q9Basis0
#check @Kissing3D.q9Basis1
#check @Kissing3D.q9Basis2
#check @Kissing3D.q9Basis3
#check @Kissing3D.q9Basis4
#check @Kissing3D.q9Basis5
#check @Kissing3D.q9Basis6
#check @Kissing3D.q9Basis7
#check @Kissing3D.q9Basis8
#check @Kissing3D.q9Basis9
#check @Kissing3D.q9Basis10
#check @Kissing3D.q9Basis11
#check @Kissing3D.q9Basis12
#check @Kissing3D.q9Basis13
#check @Kissing3D.q9Basis14
#check @Kissing3D.q9Basis15
#check @Kissing3D.q9Basis16
#check @Kissing3D.q9Basis17
#check @Kissing3D.q9Basis18
#check @Kissing3D.kernel9
#print axioms Kissing3D.kernel9
#check @Kissing3D.sq_expand
#print axioms Kissing3D.sq_expand
#check @Kissing3D.pd_nine
#print axioms Kissing3D.pd_nine
#check @Kissing3D.lp_bound
#print axioms Kissing3D.lp_bound
#check @Kissing3D.card_le_thirteen
#print axioms Kissing3D.card_le_thirteen
#check @Kissing3D.musinF
#check @Kissing3D.musinF_one
#print axioms Kissing3D.musinF_one
#check @Kissing3D.musin_f_nonpos
#print axioms Kissing3D.musin_f_nonpos
#check @Kissing3D.musin_lemma2
#print axioms Kissing3D.musin_lemma2
#check @Kissing3D.musinF_le_antipode
#print axioms Kissing3D.musinF_le_antipode
#check @Kissing3D.musin_h_zero
#print axioms Kissing3D.musin_h_zero
#check @Kissing3D.musin_h_one
#print axioms Kissing3D.musin_h_one
#check @Kissing3D.dot3_eq_inner
#print axioms Kissing3D.dot3_eq_inner
#check @Kissing3D.dot3_self_of_norm
#print axioms Kissing3D.dot3_self_of_norm
#check @Kissing3D.dot3_le_half
#print axioms Kissing3D.dot3_le_half
#check @Kissing3D.kissing_le_thirteen
#print axioms Kissing3D.kissing_le_thirteen
#check @Kissing3D.card_neighbors_le_thirteen
#print axioms Kissing3D.card_neighbors_le_thirteen
#check @Kissing3D.contactCount_le_thirteen
#print axioms Kissing3D.contactCount_le_thirteen
#check @Kissing3D.energy
#check @Kissing3D.energy_ge_thirteen
#print axioms Kissing3D.energy_ge_thirteen
#check @Kissing3D.energy_ge_twelve
#print axioms Kissing3D.energy_ge_twelve
#check @Kissing3D.cross3
#check @Kissing3D.cross3_zero
#print axioms Kissing3D.cross3_zero
#check @Kissing3D.cross3_one
#print axioms Kissing3D.cross3_one
#check @Kissing3D.cross3_two
#print axioms Kissing3D.cross3_two
#check @Kissing3D.parseval3
#print axioms Kissing3D.parseval3
#check @Kissing3D.azimuth_sq
#print axioms Kissing3D.azimuth_sq
#check @Kissing3D.cos_two_pi_div_five
#print axioms Kissing3D.cos_two_pi_div_five
#check @Kissing3D.lt_cos_two_pi_div_five
#print axioms Kissing3D.lt_cos_two_pi_div_five
#check @Kissing3D.gap_bounds
#print axioms Kissing3D.gap_bounds
#check @Kissing3D.no_five
#print axioms Kissing3D.no_five
#check @Kissing3D.lagrange3
#print axioms Kissing3D.lagrange3
#check @Kissing3D.cauchy3
#print axioms Kissing3D.cauchy3
#check @Kissing3D.cap_card_le_four
#print axioms Kissing3D.cap_card_le_four
#check @Kissing3D.dot3_sum_right
#print axioms Kissing3D.dot3_sum_right
#check @Kissing3D.dot3_sum_both
#print axioms Kissing3D.dot3_sum_both
#check @Kissing3D.cap_copositive
#print axioms Kissing3D.cap_copositive
#check @Kissing3D.musinMaj2
#check @Kissing3D.musinF_le_maj2
#print axioms Kissing3D.musinF_le_maj2
#check @Kissing3D.musin_h_1
#print axioms Kissing3D.musin_h_1
#check @Kissing3D.musin_h_2
#print axioms Kissing3D.musin_h_2
#check @Kissing3D.MusinH3
#check @Kissing3D.MusinH4
#check @Kissing3D.musin_cap_sum
#print axioms Kissing3D.musin_cap_sum
#check @Kissing3D.musin_row
#print axioms Kissing3D.musin_row
#check @Kissing3D.card_le_twelve
#print axioms Kissing3D.card_le_twelve
#check @Kissing3D.kissing_le_twelve
#print axioms Kissing3D.kissing_le_twelve
#check @Kissing3D.kissingBound3_of
#print axioms Kissing3D.kissingBound3_of
#check @Kissing3D.capP
#check @Kissing3D.capCondition
#check @Kissing3D.capBudget
#check @Kissing3D.capMix
#check @Kissing3D.capLow
#print axioms Kissing3D.capLow
#check @Kissing3D.capShort
#print axioms Kissing3D.capShort
#check @Kissing3D.capMid
#print axioms Kissing3D.capMid
#check @Kissing3D.capTop
#print axioms Kissing3D.capTop
#check @Kissing3D.capRest0
#print axioms Kissing3D.capRest0
#check @Kissing3D.capPeak0Left
#print axioms Kissing3D.capPeak0Left
#check @Kissing3D.capPeak0Right
#print axioms Kissing3D.capPeak0Right
#check @Kissing3D.capRest1
#print axioms Kissing3D.capRest1
#check @Kissing3D.capPeak1Left
#print axioms Kissing3D.capPeak1Left
#check @Kissing3D.capPeak1Right
#print axioms Kissing3D.capPeak1Right
#check @Kissing3D.capRest2
#print axioms Kissing3D.capRest2
#check @Kissing3D.capPeak2Left
#print axioms Kissing3D.capPeak2Left
#check @Kissing3D.capPeak2Right
#print axioms Kissing3D.capPeak2Right
#check @Kissing3D.capRest3
#print axioms Kissing3D.capRest3
#check @Kissing3D.capPeak3Left
#print axioms Kissing3D.capPeak3Left
#check @Kissing3D.capPeak3Right
#print axioms Kissing3D.capPeak3Right
#check @Kissing3D.capRest4
#print axioms Kissing3D.capRest4
#check @Kissing3D.capPeak4Left
#print axioms Kissing3D.capPeak4Left
#check @Kissing3D.capPeak4Right
#print axioms Kissing3D.capPeak4Right
#check @Kissing3D.capRest5
#print axioms Kissing3D.capRest5
#check @Kissing3D.capPeak5Left
#print axioms Kissing3D.capPeak5Left
#check @Kissing3D.capPeak5Right
#print axioms Kissing3D.capPeak5Right
#check @Kissing3D.capRest6
#print axioms Kissing3D.capRest6
#check @Kissing3D.capPeak6Left
#print axioms Kissing3D.capPeak6Left
#check @Kissing3D.capPeak6Right
#print axioms Kissing3D.capPeak6Right
#check @Kissing3D.capFirst
#print axioms Kissing3D.capFirst
#check @Kissing3D.capHigh
#print axioms Kissing3D.capHigh
#check @Kissing3D.capHeavy
#print axioms Kissing3D.capHeavy
#check @Kissing3D.capBudgetProof
#print axioms Kissing3D.capBudgetProof
#check @Kissing3D.capThree
#print axioms Kissing3D.capThree
#check @Kissing3D.capFour
#print axioms Kissing3D.capFour
#check @Kissing3D.kissingBound3
#print axioms Kissing3D.kissingBound3
#check @Fcc.mainOfTwoInputs
#print axioms Fcc.mainOfTwoInputs
#check @Fcc.uniformBallChart
#print axioms Fcc.uniformBallChart
#check @Fcc.extendPieces
#print axioms Fcc.extendPieces
#check @Fcc.squaredBallEstimate
#print axioms Fcc.squaredBallEstimate
#check @Fcc.transferBallEstimate
#print axioms Fcc.transferBallEstimate
#check @Fcc.rigidityProof
#print axioms Fcc.rigidityProof
#check @Fcc.mainOfHales
#print axioms Fcc.mainOfHales
#check @Fcc.Goel.shellCountNear
#check @Fcc.Goel.shellCoverNear
#check @Fcc.Goel.shellClass
#check @Fcc.Goel.packingGap
#print axioms Fcc.Goel.packingGap
#check @Fcc.Goel.halesOfGap
#print axioms Fcc.Goel.halesOfGap
#check @Fcc.Goel.halesOfShell
#print axioms Fcc.Goel.halesOfShell
#check @Fcc.Goel.countNearProof
#print axioms Fcc.Goel.countNearProof
#check @Fcc.Goel.Ring.alpha
#check @Fcc.Goel.Ring.beta
#check @Fcc.Goel.Ring.ordinary
#check @Fcc.Goel.Ring.exceptional
#check @Fcc.Goel.Ring.cos_alpha
#print axioms Fcc.Goel.Ring.cos_alpha
#check @Fcc.Goel.Ring.sin_alpha
#print axioms Fcc.Goel.Ring.sin_alpha
#check @Fcc.Goel.Ring.cos_beta
#print axioms Fcc.Goel.Ring.cos_beta
#check @Fcc.Goel.Ring.sin_beta
#print axioms Fcc.Goel.Ring.sin_beta
#check @Fcc.Goel.Ring.cos_ordinary
#print axioms Fcc.Goel.Ring.cos_ordinary
#check @Fcc.Goel.Ring.sin_ordinary
#print axioms Fcc.Goel.Ring.sin_ordinary
#check @Fcc.Goel.Ring.cos_exceptional
#print axioms Fcc.Goel.Ring.cos_exceptional
#check @Fcc.Goel.Ring.sin_exceptional
#print axioms Fcc.Goel.Ring.sin_exceptional
#check @Fcc.Goel.Ring.pi_div_three_lt_alpha
#print axioms Fcc.Goel.Ring.pi_div_three_lt_alpha
#check @Fcc.Goel.Ring.alpha_lt_pi_div_two
#print axioms Fcc.Goel.Ring.alpha_lt_pi_div_two
#check @Fcc.Goel.Ring.pi_div_two_lt_beta
#print axioms Fcc.Goel.Ring.pi_div_two_lt_beta
#check @Fcc.Goel.Ring.beta_lt_two_pi_div_three
#print axioms Fcc.Goel.Ring.beta_lt_two_pi_div_three
#check @Fcc.Goel.Ring.cos_four_alpha
#print axioms Fcc.Goel.Ring.cos_four_alpha
#check @Fcc.Goel.Ring.five_alpha_lt
#print axioms Fcc.Goel.Ring.five_alpha_lt
#check @Fcc.Goel.Ring.four_alpha_add_beta_gt
#print axioms Fcc.Goel.Ring.four_alpha_add_beta_gt
#check @Fcc.Goel.Ring.cos_three_beta
#print axioms Fcc.Goel.Ring.cos_three_beta
#check @Fcc.Goel.Ring.alpha_add_three_beta_gt
#print axioms Fcc.Goel.Ring.alpha_add_three_beta_gt
#check @Fcc.Goel.Ring.cos_two_alpha_add_beta
#print axioms Fcc.Goel.Ring.cos_two_alpha_add_beta
#check @Fcc.Goel.Ring.two_alpha_add_beta_gt
#print axioms Fcc.Goel.Ring.two_alpha_add_beta_gt
#check @Fcc.Goel.Ring.cos_of_ordinary_range
#print axioms Fcc.Goel.Ring.cos_of_ordinary_range
#check @Fcc.Goel.Ring.sin_of_ordinary_range
#print axioms Fcc.Goel.Ring.sin_of_ordinary_range
#check @Fcc.Goel.Ring.ordinary_pair_eq
#print axioms Fcc.Goel.Ring.ordinary_pair_eq
#check @Fcc.Goel.Ring.makeAxes
#print axioms Fcc.Goel.Ring.makeAxes
#check @Fcc.Goel.Ring.angleExists
#print axioms Fcc.Goel.Ring.angleExists
#check @Fcc.Goel.Ring.turnZero
#print axioms Fcc.Goel.Ring.turnZero
#check @Fcc.Goel.Ring.turnDot
#print axioms Fcc.Goel.Ring.turnDot
#check @Fcc.Goel.Ring.turnAxes
#print axioms Fcc.Goel.Ring.turnAxes
#check @Fcc.Goel.Ring.turnAdd
#print axioms Fcc.Goel.Ring.turnAdd
#check @Fcc.Goel.Ring.Axes
#check @Fcc.Goel.Ring.turn
#check @Fcc.Goel.Ring.turnN
#check @Fcc.Goel.Ring.link
#check @Fcc.Goel.Ring.Shell
#check @Fcc.Goel.Ring.Arc
#check @Fcc.Goel.Ring.ListFour
#check @Fcc.Goel.hasHexagon
#check @Fcc.Goel.hexCompletes
#print axioms Fcc.Goel.hexCompletes
#check @Fcc.Goel.Ring.Separated
#check @Fcc.Goel.Ring.angleBound
#print axioms Fcc.Goel.Ring.angleBound
#check @Fcc.Goel.Ring.pairGaps
#print axioms Fcc.Goel.Ring.pairGaps
#check @Fcc.Goel.Ring.gapBound
#print axioms Fcc.Goel.Ring.gapBound
#check @Fcc.Goel.Ring.noSplit
#print axioms Fcc.Goel.Ring.noSplit
#check @Fcc.Goel.Ring.cornerDot
#check @Fcc.Goel.Ring.cornerBounds
#print axioms Fcc.Goel.Ring.cornerBounds
#check @Fcc.Goel.Ring.oppositeArc
#print axioms Fcc.Goel.Ring.oppositeArc
#check @Fcc.Goel.Ring.rejectExceptional
#print axioms Fcc.Goel.Ring.rejectExceptional
#check @Fcc.Goel.Ring.regularAngles
#print axioms Fcc.Goel.Ring.regularAngles
#check @Fcc.Goel.Ring.ringByEdges
#print axioms Fcc.Goel.Ring.ringByEdges
#check @Fcc.Goel.shellClassProof
#print axioms Fcc.Goel.shellClassProof
#check @Fcc.Goel.halesOfCover
#print axioms Fcc.Goel.halesOfCover
#check @Fcc.Goel.Ring.noExceptional
#print axioms Fcc.Goel.Ring.noExceptional
#check @Fcc.Goel.Ring.ringOfValues
#print axioms Fcc.Goel.Ring.ringOfValues
#check @Fcc.Goel.findHexagon
#print axioms Fcc.Goel.findHexagon
#check @Fcc.Goel.Ring.Shell.self
#print axioms Fcc.Goel.Ring.Shell.self
#check @Fcc.Goel.Ring.Shell.finite
#print axioms Fcc.Goel.Ring.Shell.finite
#check @Fcc.Goel.Ring.reverseLink
#print axioms Fcc.Goel.Ring.reverseLink
#check @Fcc.Goel.Ring.Axes.swap
#print axioms Fcc.Goel.Ring.Axes.swap
#check @Fcc.Goel.Ring.Axes.rev
#print axioms Fcc.Goel.Ring.Axes.rev
#check @Fcc.Goel.Ring.threeMore
#print axioms Fcc.Goel.Ring.threeMore
#check @Fcc.Goel.Ring.chooseOrder
#print axioms Fcc.Goel.Ring.chooseOrder
#check @Fcc.Goel.Ring.turnPeriod
#print axioms Fcc.Goel.Ring.turnPeriod
#check @Fcc.Goel.Ring.turnSub
#print axioms Fcc.Goel.Ring.turnSub
#check @Fcc.Goel.Ring.Arc.separated
#print axioms Fcc.Goel.Ring.Arc.separated
#check @Fcc.Goel.Ring.listFour
#print axioms Fcc.Goel.Ring.listFour
#check @Fcc.Goel.Ring.arcKinds
#print axioms Fcc.Goel.Ring.arcKinds
#check @Fcc.Goel.Ring.twoValues
#print axioms Fcc.Goel.Ring.twoValues
#check @Fcc.mainOfCover
#print axioms Fcc.mainOfCover
#check @Fcc.Goel.coverNearProof
#print axioms Fcc.Goel.coverNearProof
#check @Fcc.Goel.halesProof
#print axioms Fcc.Goel.halesProof
#check @Fcc.coerciveProof
#print axioms Fcc.coerciveProof
#check @Fcc.mainProof
#print axioms Fcc.mainProof
#check (Fcc.coerciveProof : Fcc.coerciveClaim)
#check (Fcc.mainProof : Fcc.mainClaim)
#check @Fcc.gridIndex
#check @Fcc.gridCloud
#check @Fcc.gridWitness
#check @Fcc.cloudSize
#print axioms Fcc.cloudSize
#check @Fcc.cloudBound
#print axioms Fcc.cloudBound
#check @Fcc.twoExits
#print axioms Fcc.twoExits
#check @Fcc.surfaceFromCloud
#print axioms Fcc.surfaceFromCloud
#check @Fcc.surfaceProof
#print axioms Fcc.surfaceProof
#check (Fcc.surfaceProof : Fcc.surfaceClaim)
#print Kissing3D.KissingBound3
#print Kissing3D.E3
#print Fcc.Point
#print Fcc.mainOfTwoInputs
#print Fcc.Goel.Hales12
#print Fcc.geometricRigidity
#check (Fcc.degreeOfKissing Kissing3D.kissingBound3 : Fcc.degreeClaim)
#check (Fcc.exposureOfDegree (Fcc.degreeOfKissing Kissing3D.kissingBound3) : Fcc.exposureClaim)
#check (Fcc.omittedOfDegree (Fcc.degreeOfKissing Kissing3D.kissingBound3) : Fcc.omittedClaim)
#print Fcc.layerPoint
#print Fcc.admissible
#print Fcc.mainClaim
#print Fcc.assemblyTarget
#print Fcc.mainOfHales
#print Fcc.rigidityProof
#check @Rigidity.FJMAffine.fjm_rotation
#print axioms Rigidity.FJMAffine.fjm_rotation
#print Sobolev.IsLipschitzSet
#print Rigidity.IsRotation
#print Rigidity.distSO
#check (Fcc.strainOfRigidity Fcc.rigidityProof : Fcc.bondStrainClaim)
#check (Fcc.mainOfHales : Fcc.Goel.Hales12 → Fcc.mainClaim)
#print Fcc.Goel.shellCountNear
#print Fcc.Goel.shellCoverNear
#print Fcc.Goel.shellClass
#check @PairCertificate.step1
#print axioms PairCertificate.step1
#check @PairCertificate.step2
#print axioms PairCertificate.step2
#check (PairCertificate.step1 : Fcc.Goel.shellCountNear)
#check (PairCertificate.step2 : Fcc.Goel.shellCoverNear)
#check (Fcc.Goel.countNearProof : Fcc.Goel.shellCountNear)
#check (Fcc.Goel.shellClassProof : Fcc.Goel.shellClass)
#check (Fcc.Goel.halesOfCover : Fcc.Goel.shellCoverNear → Fcc.Goel.Hales12)
#check (Fcc.mainOfCover : Fcc.Goel.shellCoverNear → Fcc.mainClaim)
#check (Fcc.mainOfHales Fcc.Goel.halesProof : Fcc.mainClaim)
#check (Fcc.rawPatchOfClassification Kissing3D.kissingBound3 (Fcc.classifiedOfHales Fcc.Goel.halesProof) : Fcc.rawPatchClaim)
#check ((Fcc.patchOfPacking Kissing3D.kissingBound3 Fcc.Goel.halesProof) : Fcc.patchClaim)
#check (Fcc.transportOfPatch (Fcc.patchOfPacking Kissing3D.kissingBound3 Fcc.Goel.halesProof) : Fcc.transportClaim)
#check ((Fcc.chartsOfRigidity (Fcc.degreeOfKissing Kissing3D.kissingBound3) (Fcc.patchOfPacking Kissing3D.kissingBound3 Fcc.Goel.halesProof) Fcc.rigidityProof Fcc.poincareProof) : Fcc.chartClaim)
#check (Fcc.centreOfChart (Fcc.degreeOfKissing Kissing3D.kissingBound3) (Fcc.chartsOfRigidity (Fcc.degreeOfKissing Kissing3D.kissingBound3) (Fcc.patchOfPacking Kissing3D.kissingBound3 Fcc.Goel.halesProof) Fcc.rigidityProof Fcc.poincareProof) : Fcc.centreClaim)
#check (Fcc.stressOfChart (Fcc.degreeOfKissing Kissing3D.kissingBound3) (Fcc.chartsOfRigidity (Fcc.degreeOfKissing Kissing3D.kissingBound3) (Fcc.patchOfPacking Kissing3D.kissingBound3 Fcc.Goel.halesProof) Fcc.rigidityProof Fcc.poincareProof) (Fcc.strainOfRigidity Fcc.rigidityProof) : Fcc.stressClaim)
#check (Fcc.assemblyOfGeometry (Fcc.degreeOfKissing Kissing3D.kissingBound3) (Fcc.patchOfPacking Kissing3D.kissingBound3 Fcc.Goel.halesProof) (Fcc.chartsOfRigidity (Fcc.degreeOfKissing Kissing3D.kissingBound3) (Fcc.patchOfPacking Kissing3D.kissingBound3 Fcc.Goel.halesProof) Fcc.rigidityProof Fcc.poincareProof) (Fcc.strainOfRigidity Fcc.rigidityProof) : Fcc.assemblyClaim)
#check (Fcc.lowerOfDegree (Fcc.degreeOfKissing Kissing3D.kissingBound3) Fcc.coerciveProof : Fcc.lowerClaim)
#check (Fcc.limitOfCoercive (Fcc.degreeOfKissing Kissing3D.kissingBound3) Fcc.coerciveProof (Fcc.chartsOfRigidity (Fcc.degreeOfKissing Kissing3D.kissingBound3) (Fcc.patchOfPacking Kissing3D.kissingBound3 Fcc.Goel.halesProof) Fcc.rigidityProof Fcc.poincareProof) : Fcc.limitClaim)
#check (Fcc.lowerFromEstimates Fcc.pruningProof Fcc.surfaceProof Fcc.coerciveProof : Fcc.lowerClaim)
#check (Fcc.mainOfCoercive (Fcc.degreeOfKissing Kissing3D.kissingBound3) Fcc.surfaceProof (Fcc.chartsOfRigidity (Fcc.degreeOfKissing Kissing3D.kissingBound3) (Fcc.patchOfPacking Kissing3D.kissingBound3 Fcc.Goel.halesProof) Fcc.rigidityProof Fcc.poincareProof) Fcc.coerciveProof : Fcc.mainClaim)
#check (Fcc.Goel.coverNearProof : Fcc.Goel.shellCoverNear)
#print Fcc.Goel.coverNearProof
#check (Fcc.Goel.halesProof : Fcc.Goel.Hales12)
#print Fcc.Goel.halesProof
#print Fcc.coerciveProof
#print Fcc.surfaceProof
#print Fcc.mainProof
