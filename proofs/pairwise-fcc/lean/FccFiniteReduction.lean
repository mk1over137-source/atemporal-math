module

public import FccReduction
public import FccUpper

/-! Remaining hypotheses after the analytic and finite construction steps. -/

public section

namespace Fcc

/-- The outstanding inputs to this reduction include the entire separated energy
estimate and the entire limiting argument. -/
theorem assembleAfterUpper (hd : degreeClaim) (ha : areaClaim)
    (he : assemblyClaim) (hlim : limitClaim) : mainClaim :=
  assembleFromEstimates latticeSumProof packingProof pruningProof hd ha he upperProof hlim

end Fcc
