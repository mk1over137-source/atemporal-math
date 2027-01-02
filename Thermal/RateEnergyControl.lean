/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEnergyEstimate

@[expose] public section

/-!
# Control of the individual boundary logarithms
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem pole_denom_lower {a : ℂ} (z : Circle) :
    (1 - ‖a‖ ^ 2) / 2 ≤ ‖1 - a * (z : ℂ)‖ := by
  have hi := norm_sub_norm_le (1 : ℂ) (a * z)
  rw [norm_one, norm_mul, Circle.norm_coe, mul_one] at hi
  linarith only [hi, sq_nonneg (1 - ‖a‖)]

theorem pool_log_control {a : ℂ} {x : ℝ} (hx : 0 ≤ x) (ha : ‖a‖ < 1)
    (h : width x ^ 2 / 16384 ≤ 1 - ‖a‖ ^ 2) (z : Circle) :
    |log ‖1 - a * (z : ℂ)‖| ≤ x + log 32768 := by
  have hl : width x ^ 2 / 32768 ≤ ‖1 - a * (z : ℂ)‖ := by
    linarith only [h, pole_denom_lower (a := a) z]
  have hr : ‖1 - a * (z : ℂ)‖ ≤ 32768 := by linarith only [ha, pole_denom_upper a z]
  rw [abs_le]
  exact ⟨by linarith only [width_log_lower (by norm_num) hl],
    (log_le_log (pole_denom ha z) hr).trans (le_add_of_nonneg_left hx)⟩
end Thermal.Stability.Rate
