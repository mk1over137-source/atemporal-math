/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingDefs

@[expose] public section

/-!
# A logarithmic tail estimate retaining the entropy remainder
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {x c t A : ℝ}

private theorem tilted_tail (hx : 0 ≤ x) (hc : 0 < c) (ht : 0 < t) (hA : A ≤ -log t) :
    |x - c| * (-log t - A) ≤
      2 * (x * log (x / c) - x + c) + 2 * c * exp (-A / 2) * t ^ (-(1 / 2 : ℝ)) := by
  rw [rpow_def_of_pos ht]
  rcases le_total x c with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have hs := add_one_le_exp (-A / 2 + log t * (-(1 / 2)))
    rw [exp_add] at hs
    have hg := (sq_nonneg _).trans (sqrt_gap_le hx hc)
    linarith only [mul_le_mul_of_nonneg_left hs hc.le, hg, hc, mul_nonneg hx (sub_nonneg.mpr hA)]
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  have hp := hc.trans_le h
  have hs := add_one_le_exp (-A / 2 + log t * (-(1 / 2)) - log (x / c))
  rw [exp_sub, exp_log (div_pos hp hc), exp_add, div_div_eq_mul_div, le_div_iff₀ hp] at hs
  linarith only [hs, hc, mul_nonneg hc.le (sub_nonneg.mpr hA)]

/-- Fix a truncation before sending the relative entropy to zero. -/
theorem log_residual (hx : 0 ≤ x) (hc : 0 < c) (ht : 0 < t) (hu : t ≤ 2) (hA : 2 ≤ A) :
    ‖(x - c) * -log t‖ ≤ A * |x - c| +
      2 * (x * log (x / c) - x + c) + 2 * c * exp (-A / 2) * t ^ (-(1 / 2 : ℝ)) := by
  rw [Real.norm_eq_abs, abs_mul]
  rcases le_total A (-log t) with h | h
  · rw [abs_of_nonneg (by linarith only [hA, h] : 0 ≤ -log t)]
    linarith only [tilted_tail hx hc ht h]
  have hk : |-log t| ≤ A := abs_le.mpr ⟨neg_le_neg (((log_le_self ht.le).trans hu).trans hA), h⟩
  have hg := (sq_nonneg _).trans (sqrt_gap_le hx hc)
  calc
    _ ≤ A * |x - c| := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)
    _ ≤ _ := le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))

end Thermal.Stability.Rate.Leading
