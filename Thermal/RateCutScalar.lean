/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateDefectMain

@[expose] public section

/-!
# The shifted interaction paid for by a separation length

The diagonal value is log 2 under the total real logarithm.
The set of radii separating coincident points is empty.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

/-- The logarithmic kernel shifted to vanish at antipodal pairs. -/
def crossLog (x y : Circle) := log 2 - log (dist x y)

theorem crossLog_nonneg (x y : Circle) : 0 ≤ crossLog x y := by
  unfold crossLog
  rcases dist_nonneg (x := x) (y := y) |>.eq_or_lt with h | h
  · rw [← h, log_zero, sub_zero]
    exact log_nonneg (by norm_num)
  exact sub_nonneg.mpr (log_le_log h (chord_le_two x y))

theorem length_crossLog (x y : Circle) :
    dist x y * crossLog x y ≤ 2 - dist x y := by
  rcases dist_nonneg (x := x) (y := y) |>.eq_or_lt with h | h
  · rw [← h, zero_mul, sub_zero]
    norm_num
  have ht := log_le_sub_one_of_pos (div_pos two_pos h)
  rw [log_div two_pos.ne' h.ne'] at ht
  unfold crossLog
  have hp := mul_le_mul_of_nonneg_left ht h.le
  rwa [mul_sub (dist x y) (_ / _), mul_div_cancel₀ _ h.ne', mul_one] at hp

theorem antipodal_squares (x y : Circle) : dist x y ^ 2 + dist x (-y) ^ 2 = 4 := by
  rw [chord_square, chord_square, Circle.coe_neg, map_neg, mul_neg, Complex.neg_re]
  ring
end Thermal.Stability.Rate
