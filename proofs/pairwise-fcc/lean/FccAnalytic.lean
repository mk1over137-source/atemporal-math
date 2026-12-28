module

public import FccTail
public import FccPacking
public import FccSeries
public import FccPrune

/-! P03–04. Discharge the two summability inputs of the previous assembly. -/

public section

namespace Fcc

/-- Both the majorant and the error constant are uniform in the interaction. -/
theorem latticeSumProof : latticeSumClaim :=
  latticeSumOfTail tailProof packingProof

/-- Arbitrary finite sets reduce to nonempty separated sets with a quantitative
penalty for each discarded site. -/
theorem pruningProof : pruningClaim :=
  pruningOfEstimates tailProof packingProof latticeSumProof

end Fcc
