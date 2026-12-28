import FccWithCover
import CoverAnnulus

/-! The second certificate from @bigdog69-lab completes the contact classification.
The energy theorem uses Goel's local work and the rigidity theorem of Conti et al.
See the third-party notices for the exact sources and changes. -/

namespace Fcc.Goel

theorem coverNearProof : shellCoverNear := PairCertificate.step2

theorem halesProof : Hales12 := halesOfCover coverNearProof

end Fcc.Goel

namespace Fcc

theorem coerciveProof : coerciveClaim := by
  have hd := degreeOfKissing Kissing3D.kissingBound3
  have hp := patchOfPacking Kissing3D.kissingBound3 Goel.halesProof
  have hc := chartsOfRigidity hd hp rigidityProof poincareProof
  exact coerciveOfAssembly packingProof hd
    (assemblyOfGeometry hd hp hc (strainOfRigidity rigidityProof))

theorem mainProof : mainClaim := mainOfHales Goel.halesProof

end Fcc

