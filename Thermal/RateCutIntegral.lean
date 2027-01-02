/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCutData

@[expose] public section

/-!
# The integral over cuts for one ordered pair

The measure of separating cuts is at most the chord distance.
Thus a single bound covers arbitrarily close and distant pairs.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Set

theorem cut_length (x y : Circle) :
    cutBase.real (Ioc (dist x 1) (dist y 1)) ≤ dist x y := by
  rw [cutBase, measureReal_restrict_apply measurableSet_Ioc]
  refine (measureReal_mono inter_subset_left).trans ?_
  rw [volume_real_Ioc]
  refine max_le ?_ dist_nonneg
  rw [dist_comm x y]
  exact (le_abs_self _).trans (abs_dist_sub_le y x 1)

theorem pair_average (x y : Circle) :
    (∫ t, crossAt t (x, y) ∂cutBase) ≤ 8 * (axisCost x + axisCost y) := by
  unfold crossAt
  rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul]
  by_cases h : (Ioc (dist x 1) (dist y 1) ∩ Icc (3 / 4) (5 / 4)).Nonempty
  · obtain ⟨t, ⟨hx, hy⟩, ht, ht'⟩ := h
    refine (mul_le_mul_of_nonneg_right (cut_length x y) (crossLog_nonneg x y)).trans
      ((length_crossLog x y).trans ((antipodal_cost x y).trans ?_))
    rw [mul_add]
    exact add_le_add (axis_left (hx.le.trans ht')) (axis_right (ht.trans hy))
  rw [cutBase, measureReal_restrict_apply measurableSet_Ioc, not_nonempty_iff_eq_empty.mp h,
    measureReal_empty, zero_mul]
  exact mul_nonneg (by norm_num) (add_nonneg (axisCost_nonneg _) (axisCost_nonneg _))
end Thermal.Stability.Rate
