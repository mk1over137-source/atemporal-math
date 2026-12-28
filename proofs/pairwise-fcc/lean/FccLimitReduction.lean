module

public import FccFiniteReduction
public import FccPeriod
public import FccDegree

/-! P02. Eliminate the limit hypothesis by the periodic rigidity proof. -/

public section

namespace Fcc

/-- No periodic or thermodynamic hypothesis is needed given the geometric
statements and the coercive inequality on separated finite samples. -/
theorem mainOfCoercive (hd : degreeClaim) (hs : surfaceClaim) (hchart : chartClaim)
    (hc : coerciveClaim) : mainClaim :=
  assemble latticeSumProof (lowerFromEstimates pruningProof hs hc) upperProof
    (limitOfCoercive hd hc hchart)

/-- A second reduction using the exact kissing input, the area inequalities,
the chart statement and the quantitative energy estimate of P35 and P37. -/
theorem mainOfGeometryAndAssembly
    (hk : ∀ S : Finset Point, (∀ x ∈ S, ‖x‖ = 1) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ dist x y) → S.card ≤ 12)
    (ha : areaClaim) (hchart : chartClaim) (he : assemblyClaim) : mainClaim := by
  have hd := degreeOfKissing hk
  exact mainOfCoercive hd (surfaceOfArea ha hd) hchart
    (coerciveOfAssembly packingProof hd he)

end Fcc
