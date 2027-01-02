/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateProfileBound

@[expose] public section

/-!
# Uniform pointwise comparison with assigned products

Use the selected term before taking the power. No regularity, strict
positivity or integral bound on the profile is needed in this step.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {γ : ℝ}

theorem assigned_cap (hν : ν.real Set.univ = 2 * π) (m : ℕ) (hγ : 0 ≤ γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℂ, ‖a‖ < 1 → ‖b‖ < 1 →
      ∀ s : Circle → ℝ, (∀ z, 0 ≤ s z) → ∀ x : Fin (m + 1) → Circle,
        weight ν γ (pool m a b) s x ≤ C * ∑ i, assigned γ s i a b x := by
  obtain ⟨C, hC, h⟩ := unit_cap hν m
  have hk := costFactor_pos (m + 1) γ
  refine ⟨costFactor (m + 1) γ * C ^ γ, by positivity, ?_⟩
  intro a b ha hb s hs x
  obtain ⟨i, hi⟩ := h a b ha hb x
  have hp := independent_pos i ha hb x
  calc
    _ ≤ costFactor (m + 1) γ * (C * independent i a b x) ^ γ *
        ∏ j, s (x j) ^ (1 - γ) := by
      rw [weight_power]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (rpow_le_rpow (weight_nonneg _ _ _ (fun _ => zero_le_one) _) hi hγ) hk.le)
        (Finset.prod_nonneg fun _ _ => rpow_nonneg (hs _) _)
    _ = costFactor (m + 1) γ * C ^ γ * assigned γ s i a b x := by
      rw [assigned_eq γ s i ha hb, mul_rpow hC.le hp.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (fun j _ => assigned_nonneg γ hs j ha hb x) (Finset.mem_univ i)) (by positivity)

end Thermal.Stability.Rate
