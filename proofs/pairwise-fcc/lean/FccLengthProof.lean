module

public import FccCharts
import Mathlib.Tactic.LinearCombination

/-!
P29. The reverse triangle inequality bounds the squared length change in the
exact remainder formula. Compare Goel, `Crystal.Geo.dist_second_order`, for the
two bounds in a general real inner product space.
-/

public section

namespace Fcc

/-- The error in the first variation of length equals a nonnegative quadratic remainder. -/
theorem lengthEstimate : lengthClaim := by
  intro v z hv d err
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hden : 0 < 2 * ‖v‖ := mul_pos two_pos hpos
  have identity : err = (‖z‖ ^ 2 - d ^ 2) / (2 * ‖v‖) := by
    dsimp only [err, d]
    rw [eq_div_iff hden.ne', mul_comm (2 : ℝ) ‖v‖, ← mul_assoc, sub_mul,
      div_mul_cancel₀ _ hpos.ne']
    linear_combination norm_add_sq_real v z
  have hd : d ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg (norm_nonneg z)]
    simpa only [add_sub_cancel_left] using abs_norm_sub_norm_le (v + z) v
  refine ⟨identity, ?_⟩
  rw [identity]
  exact ⟨div_nonneg (sub_nonneg.mpr hd) hden.le,
    div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg d)) hden.le⟩

end Fcc
