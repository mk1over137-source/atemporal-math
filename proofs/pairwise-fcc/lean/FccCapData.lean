module

public import FccKissingCore

@[expose] public section

namespace Kissing3D

/-- Wrzos's degree-five majorant with the cap rescaled to the unit interval. -/
noncomputable def capP (x : ℝ) : ℝ := musinMaj2 ((41 * x + 59) / 100)

/-- Constraint in terms of the sum and the sum of squares. -/
def capCondition (s q : ℝ) : Prop := 2 * (59/100 * s + 41/100 * q)^2 ≤ q + s^2

/-- The four-variable inequality also covers three terms by padding at zero. -/
def capBudget : Prop :=
  ∀ x y z w : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ z → z ≤ 1 → 0 ≤ w → w ≤ 1 →
    capCondition (x+y+z+w) (x^2+y^2+z^2+w^2) →
    capP x + capP y + capP z + capP w ≤ 2889/1000

/-- Mix the sum bound and the affine bound on the residual quadratic mass. -/
noncomputable def capMix (x s t : ℝ) : ℝ :=
  t * (s-x)^2 + (1-t) * (1 - 27/100*(s-1) - x^2)

end Kissing3D
