module

public import FccSolution
public import FccPoincare

/-! P01–P42. The three remaining dependencies of the energy theorem. -/

public section

namespace Fcc

/-- Theorem 1 from the exact kissing bound in three dimensions, Hales's
contact classification and geometric rigidity on balls. -/
theorem mainOfThreeInputs
    (hk : ∀ S : Finset Point, (∀ x ∈ S, ‖x‖ = 1) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ dist x y) → S.card ≤ 12)
    (hh : Goel.Hales12) (hf : geometricRigidity) : mainClaim :=
  mainOfFourInputs hk hh hf poincareProof

end Fcc
