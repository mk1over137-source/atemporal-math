/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCommon

@[expose] public section

/-!
# Undoing the normalization of the error

The cost of using d+w instead of w is a single additional term of order d.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {d γ w K M v : ℝ}

theorem rescale_le (hγ : 0 ≤ γ) (hg : γ ≤ 1) (hd : 0 < d) (hw : 0 ≤ w) (hv : d ≤ v) :
    d ^ γ * (d + w) ^ (1 - γ) ≤ v + d ^ γ * w ^ (1 - γ) := by
  refine (mul_le_mul_of_nonneg_left
    (rpow_add_le_add_rpow hd.le hw (sub_nonneg.mpr hg) (sub_le_self _ hγ))
    (rpow_nonneg hd.le γ)).trans ?_
  rw [mul_add, ← rpow_add hd, show γ + (1 - γ) = 1 by ring, rpow_one]
  exact add_le_add hv le_rfl

/-- Coefficient of the total wrong-side estimate for one coordinate. -/
def wrongCost (γ K M : ℝ) :=
  K ^ γ * (K ^ (1 - γ) * M + remainderCost K)

theorem remainderCost_pos (hk : 0 ≤ K) : 0 < remainderCost K := by
  unfold remainderCost
  positivity

theorem wrongCost_pos (γ : ℝ) (hk : 0 < K) (hM : 0 ≤ M) : 0 < wrongCost γ K M :=
  mul_pos (rpow_pos_of_pos hk _) (add_pos_of_nonneg_of_pos
    (mul_nonneg (rpow_nonneg hk.le _) hM) (remainderCost_pos hk.le))

end Thermal.Stability.Rate
