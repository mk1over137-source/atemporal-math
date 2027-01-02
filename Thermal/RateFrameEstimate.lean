/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateFrameShift

@[expose] public section

/-!
# Separation from two shifted norm tests
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius
open scoped ComplexConjugate

theorem fitted_separation {a b : ℂ} {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (h₁ : ‖pole (-south d) a‖ ≤ 1 / 2) (h₂ : ‖pole (south d) b‖ ≤ 1 / 2) :
    d ^ 2 / 64 ≤ separation a b := by
  have hs := south_interior hd hd'
  have hl := fitted_width (by rwa [norm_neg] : ‖-south d‖ < 1) ha h₁
  have hr := fitted_width hs hb h₂
  rw [norm_neg, south_norm hd', sub_sub_cancel] at hl
  rw [south_norm hd', sub_sub_cancel] at hr
  have hi := norm_sub_le (1 : ℂ) (a * conj b)
  rw [norm_one, norm_mul, Complex.norm_conj] at hi
  have ht : ‖1 - a * conj b‖ ≤ 2 := by
    linarith only [hi, hb, mul_le_of_le_one_left (norm_nonneg b) ha.le]
  apply (le_div_iff₀ (sq_pos_of_pos (pole_dist ha hb))).mpr
  refine le_trans ?_ (mul_le_mul hl hr (by positivity) (numerator ha).le)
  have hw := pow_le_pow_left₀ (norm_nonneg _) ht 2
  linarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg d)]
end Thermal.Stability.Rate
