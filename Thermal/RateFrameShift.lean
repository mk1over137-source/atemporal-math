/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEnergyMain

@[expose] public section

/-!
# A bound for every centre in the fitted disk
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius
open scoped ComplexConjugate

theorem fitted_width {a α : ℂ} (hα : ‖α‖ < 1) (ha : ‖a‖ < 1)
    (h : ‖pole α a‖ ≤ 1 / 2) : (1 - ‖α‖) / 4 ≤ 1 - ‖a‖ ^ 2 := by
  have hd : 0 < 1 - ‖α‖ := sub_pos.mpr hα
  have he := norm_sub_norm_le (1 : ℂ) (a * conj α)
  rw [norm_one, norm_mul, Complex.norm_conj] at he
  have hl := (sub_le_sub_left (mul_le_of_le_one_left (norm_nonneg α) ha.le) 1).trans he
  have hr : 3 / 4 ≤ 1 - ‖pole α a‖ ^ 2 := by
    linarith only [pow_le_pow_left₀ (norm_nonneg _) h 2]
  have hi := mul_le_mul hr (pow_le_pow_left₀ hd.le hl 2) (sq_nonneg _) (by linarith only [hr])
  rw [pole_width hα ha, div_mul_cancel₀ _ (sq_pos_of_pos (pole_dist ha hα)).ne'] at hi
  have hw : 1 - ‖α‖ ^ 2 ≤ 2 * (1 - ‖α‖) := by linarith only [sq_nonneg (1 - ‖α‖)]
  apply le_of_mul_le_mul_left _ hd
  linarith only [hi, mul_le_mul_of_nonneg_right hw (numerator ha).le, sq_nonneg (1 - ‖α‖)]
end Thermal.Stability.Rate
