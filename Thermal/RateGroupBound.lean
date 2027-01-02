/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateFitControl

@[expose] public section

/-!
# Combining the two fit budgets without losing a factor of two
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem combine_fit {c₁ c₂ F₁ F₂ R₁ R₂ : ℝ} (h₁ : 0 < c₁) (h₂ : 0 < c₂)
    (h : F₁ + F₂ < min c₁ c₂ / 64) (p : 0 ≤ R₁) (q : 0 ≤ R₂)
    (a : c₁ * R₁ ≤ F₁) (b : c₂ * R₂ ≤ F₂) :
    R₁ + R₂ ≤ 1 / 64 ∧ min c₁ c₂ * (R₁ + R₂) ≤ F₁ + F₂ := by
  have hc := lt_min h₁ h₂
  have he : min c₁ c₂ * (R₁ + R₂) ≤ F₁ + F₂ := by
    rw [mul_add]
    exact add_le_add ((mul_le_mul_of_nonneg_right (min_le_left _ _) p).trans a)
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) q).trans b)
  refine ⟨le_of_mul_le_mul_left ?_ hc, he⟩
  linarith only [he, h]

end Thermal.Stability.Rate
