/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEventIdentity

@[expose] public section

/-!
# Axis comparison before conditioning
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem axis_pointwise (z : Circle) (x : ℝ) {f g : ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    axisCost z * x ≤ 4 * |x - (f + g)| + (dist z 1 ^ 2 * f + dist z (-1) ^ 2 * g) := by
  have hl : axisCost z ≤ dist z 1 ^ 2 := min_le_left _ _
  have hr : axisCost z ≤ dist z (-1) ^ 2 := min_le_right _ _
  have he := (mul_le_mul_of_nonneg_left (le_abs_self (x - (f + g))) (axisCost_nonneg z)).trans
    (mul_le_mul_of_nonneg_right (axisCost_le z) (abs_nonneg _))
  linarith only [he, mul_le_mul_of_nonneg_right hl hf, mul_le_mul_of_nonneg_right hr hg]
end Thermal.Stability.Rate
