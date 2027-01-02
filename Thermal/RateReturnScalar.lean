/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateFrameMain

@[expose] public section

/-!
# A linear bound for the quadratic remainder
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

/-- The excess paid per unit of discarded mass. -/
def quadraticCost (T γ : ℝ) := 2 * (|T| + log 2) / γ

theorem quadraticCost_pos (T : ℝ) {γ : ℝ} (hγ : 0 < γ) : 0 < quadraticCost T γ := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  unfold quadraticCost
  positivity

theorem quadratic_price {T γ p D : ℝ} (hγ : 0 < γ) (hp : 0 ≤ p) (hq : p ≤ 1 / 2)
    (hd : 0 ≤ D) (h : γ * p * (1 - p) * D ≤ T + binEntropy p) :
    p ^ 2 * D ≤ p * quadraticCost T γ := by
  have h₁ : 0 ≤ γ * p * D := by positivity
  have h₂ : p * D ≤ quadraticCost T γ := by
    unfold quadraticCost
    apply (le_div_iff₀ hγ).mpr
    linarith only [mul_le_mul_of_nonneg_left hq h₁, h, le_abs_self T,
      binEntropy_le_log_two (p := p)]
  rw [sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left h₂ hp
end Thermal.Stability.Rate
