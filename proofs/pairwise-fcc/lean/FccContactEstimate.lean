-- The individual spherical estimate is due to @bigdog69-lab, under Apache 2.0.
-- This is the application to the fixed FCC statement. See ../pinned/NOTICE and LICENSE.
import FccShellReduction
import ContactCount

namespace Fcc.Goel

/-- The four-neighbour count from the verified radial and angular exclusions. -/
theorem countNearProof : shellCountNear := PairCertificate.step1

end Fcc.Goel
