/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEnergyBound

@[expose] public section

/-!
# A product bound gives both individual widths
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius
open scoped ComplexConjugate

variable {a b : ℂ} {d : ℝ}

theorem width_product (hs : 1 / 16 ≤ ‖1 - a * conj b‖)
    (h : d ^ 2 / 64 ≤ separation a b) :
    d ^ 2 / 16384 ≤ (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) := by
  have hp : 0 < ‖1 - a * conj b‖ := by linarith only [hs]
  have hl := pow_le_pow_left₀ (by norm_num) hs 2
  have he := (le_div_iff₀ (sq_pos_of_pos hp)).mp h
  linarith only [he, mul_le_mul_of_nonneg_left hl (sq_nonneg d)]

theorem product_controls_widths (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (h : d ^ 2 / 16384 ≤ (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2)) :
    d ^ 2 / 16384 ≤ 1 - ‖a‖ ^ 2 ∧ d ^ 2 / 16384 ≤ 1 - ‖b‖ ^ 2 :=
  ⟨h.trans (mul_le_of_le_one_right (numerator ha).le (sub_le_self _ (sq_nonneg _))),
    h.trans (mul_le_of_le_one_left (numerator hb).le (sub_le_self _ (sq_nonneg _)))⟩
end Thermal.Stability.Rate
