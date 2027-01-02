/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEnergyData

@[expose] public section

/-!
# Controlling the heavy centre except at equal masses
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius
open scoped ComplexConjugate

theorem centred_sizes {a b : ℂ} {m : ℕ} (hm : 0 < m) (ha : ‖a‖ < 1)
    (h : ‖a + m * b‖ ≤ (m + 1 : ℝ) / 4 + 1 / 8) :
    1 / 16 ≤ ‖1 - a * conj b‖ ∧ (m = 1 ∨ 1 / 16 ≤ 1 - ‖b‖ ^ 2) := by
  by_cases he : m = 1
  · subst m
    norm_num at h
    have hl := singleton_denom ha (b := b) (by linarith only [h])
    exact ⟨by linarith only [hl], Or.inl rfl⟩
  have hb := large_group_centre (by omega) ha h
  have hr := norm_sub_norm_le (1 : ℂ) (a * conj b)
  rw [norm_one, norm_mul, Complex.norm_conj] at hr
  have hj := mul_le_of_le_one_left (norm_nonneg b) ha.le
  refine ⟨by linarith only [hr, hj, hb], Or.inr ?_⟩
  have ht := mul_le_of_le_one_left (norm_nonneg b) (by linarith only [hb] : ‖b‖ ≤ 1)
  nlinarith only [ht, hb]
end Thermal.Stability.Rate
