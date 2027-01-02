/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingMorrisPair

@[expose] public section

/-!
# The two root moments at the interaction power

The negative power is restricted to 2γ < 1. The telescoping products
include counts zero and one, so no subtraction in the naturals occurs.
-/

open MeasureTheory Real Set Finset

noncomputable section

namespace Thermal.Stability.Rate.Leading.Morris

variable {γ : ℝ}

private theorem negative_product (hγ : 0 < γ) (hg : γ < 1 / 2) (n : ℕ) :
    (∏ j ∈ Finset.range n, ratio (1 + γ * j) (-γ)) =
      Gamma (1 - 2 * γ) * Gamma (1 + γ * n - γ) /
        (Gamma (1 - γ) * Gamma (1 + γ * n - 2 * γ)) := by
  have h₁ := Gamma_pos_of_pos (show 0 < 1 - γ by linarith)
  have h₂ := Gamma_pos_of_pos (show 0 < 1 - 2 * γ by linarith)
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, Nat.cast_zero, mul_zero, add_zero]
    rw [mul_comm (Gamma (1 - 2 * γ)), div_self (mul_pos h₁ h₂).ne']
  | succ n ih =>
    have hn : 0 ≤ γ * n := by positivity
    have h₃ := Gamma_pos_of_pos (show 0 < 1 + γ * n - γ by linarith)
    have h₄ := Gamma_pos_of_pos (show 0 < 1 + γ * n - 2 * γ by linarith)
    rw [prod_range_succ, ih, ratio, Nat.cast_succ,
      show 1 + γ * (n + 1) - γ = 1 + γ * n by ring,
      show 1 + γ * (n + 1) - 2 * γ = 1 + γ * n - γ by ring,
      show 1 + γ * n + 2 * -γ = 1 + γ * n - 2 * γ by ring, ← sub_eq_add_neg]
    field_simp

private theorem positive_product (hγ : 0 < γ) (n : ℕ) :
    (∏ j ∈ Finset.range n, ratio (1 + γ * j) γ) =
      Gamma (1 + γ * (n + 1)) / (Gamma (1 + γ) * Gamma (1 + γ * n)) := by
  have h₁ := Gamma_pos_of_pos (show 0 < 1 + γ by positivity)
  induction n with
  | zero => simp [Gamma_one, div_self h₁.ne']
  | succ n ih =>
    have h₂ := Gamma_pos_of_pos (show 0 < 1 + γ * n by positivity)
    have h₃ := Gamma_pos_of_pos (show 0 < 1 + γ * (n + 1) by positivity)
    rw [prod_range_succ, ih, ratio, Nat.cast_succ,
      show 1 + γ * n + γ = 1 + γ * (n + 1) by ring,
      show 1 + γ * n + 2 * γ = 1 + γ * (n + 1 + 1) by ring]
    field_simp

variable (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real Set.univ = 2 * π)
include hν

/-- The pointwise formula for the root singularity at any prescribed pole. -/
theorem moment_negative (hγ : 0 < γ) (hg : γ < 1 / 2) (n : ℕ) (p : Circle) :
    moment ν n γ (-γ) p =
      Gamma (1 - 2 * γ) * Gamma (1 + γ * ((n : ℝ) - 1)) /
        (Gamma (1 - γ) * Gamma (1 + γ * ((n : ℝ) - 2))) := by
  rw [moment_formula ν hν hγ n (neg_lt_neg hg), negative_product hγ hg n,
    show 1 + γ * ((n : ℝ) - 1) = 1 + γ * n - γ by ring,
    show 1 + γ * ((n : ℝ) - 2) = 1 + γ * n - 2 * γ by ring]

/-- The moment of the positive power is the quotient of adjacent normalisations. -/
theorem moment_positive (hγ : 0 < γ) (n : ℕ) (p : Circle) :
    moment ν n γ γ p =
      Gamma (1 + γ * (n + 1)) / (Gamma (1 + γ) * Gamma (1 + γ * n)) := by
  rw [moment_formula ν hν hγ n (by linarith), positive_product hγ n]

end Thermal.Stability.Rate.Leading.Morris
