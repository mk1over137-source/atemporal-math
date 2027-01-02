/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateFrameEstimate

@[expose] public section

/-!
# Two Pinsker bounds with the same entropy budget
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem component_prices {A B R S H : ℝ} {m : ℕ} (hm : 0 < m)
    (h₁ : A ^ 2 ≤ 4 * R) (h₂ : B ^ 2 ≤ 4 * m * S)
    (h : R + S ≤ H) (hH : H ≤ 1 / 64) :
    A ≤ 1 / 4 ∧ B ≤ (m : ℝ) / 4 := by
  have hi : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < 4 * (m : ℝ) := by positivity
  have hs := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans h₂) hp
  have hr : 0 ≤ R := by linarith only [h₁, sq_nonneg A]
  constructor
  · have ha : A ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by linarith only [h₁, h, hH, hs]
    exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by rwa [sq_abs]))
  have hl : S ≤ (m : ℝ) / 64 := by linarith only [h, hH, hr, hi]
  have ht : B ^ 2 ≤ ((m : ℝ) / 4) ^ 2 := by
    linarith only [h₂, mul_le_mul_of_nonneg_left hl hp.le]
  exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rwa [sq_abs]))
end Thermal.Stability.Rate
