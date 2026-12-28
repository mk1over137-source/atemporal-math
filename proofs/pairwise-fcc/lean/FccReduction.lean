module

public import FccAssembly
public import FccCoercive
public import FccSurface
public import FccLower

/-! Conditional assembly with the lower bound reduced to estimates in the paper. -/

public section

namespace Fcc

/-- The analytic, geometric and limit obligations are explicit assumptions.
In particular, the full periodic rigidity conclusion is part of the last input. -/
theorem assembleFromEstimates (hsum : latticeSumClaim) (hp : packingClaim)
    (hpr : pruningClaim) (hd : degreeClaim) (ha : areaClaim) (he : assemblyClaim)
    (hu : upperClaim) (hlim : limitClaim) : mainClaim := by
  have hc := coerciveOfAssembly hp hd he
  have hs := surfaceOfArea ha hd
  exact assemble hsum (lowerFromEstimates hpr hs hc) hu hlim

end Fcc
