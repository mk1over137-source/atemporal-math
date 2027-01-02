/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateFitScalar

@[expose] public section

/-!
# A linear majorant for the logarithmic Jacobian

The coefficient may depend on the radius. A zero first moment
removes the entire majorant after integration.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius

variable {a : ℂ}

theorem kernel_square (a : ℂ) (z : Circle) :
    ‖1 - a * (z : ℂ)‖ ^ 2 = 1 + ‖a‖ ^ 2 - 2 * (a * (z : ℂ)).re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_mul,
    Complex.normSq_eq_norm_sq a, Complex.normSq_eq_norm_sq (z : ℂ), Circle.norm_coe]
  simp

theorem kernel_linear (ha : ‖a‖ < 1) :
    ∃ C : ℝ, ∀ z : Circle, log (K a z) ≤ C * (a * (z : ℂ)).re := by
  by_cases h : a = 0
  · exact ⟨0, fun z => by simp [K, h]⟩
  have hp := norm_pos_iff.mpr h
  refine ⟨(log (1 + ‖a‖) - log (1 - ‖a‖)) / ‖a‖, fun z => ?_⟩
  have ht : |(a * (z : ℂ)).re / ‖a‖| ≤ 1 := by
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
    exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul, Circle.norm_coe, mul_one])
  have hs := log_secant hp ha ht
  rw [mul_div_cancel₀ _ hp.ne'] at hs
  rw [log_K ha, ← show log (‖1 - a * (z : ℂ)‖ ^ 2) =
    2 * log ‖1 - a * (z : ℂ)‖ by rw [log_pow, Nat.cast_ofNat], kernel_square]
  exact hs.trans_eq (by ring)

end Thermal.Stability.Rate
