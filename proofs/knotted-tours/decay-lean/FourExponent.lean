/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import FourBase

/-! # Absorbing the linear loss and rounding the block count -/

namespace FourWalk

/-- The union bound over four windows per group retains exponential decay. -/
theorem absorb {c : ℝ} (hc : 0 < c) :
    ∃ A d : ℝ, 0 < A ∧ 0 < d ∧ ∀ g : ℕ,
      Real.exp (-(g : ℝ) / 4294967296) + 4 * g * Real.exp (-c * g) ≤
        A * Real.exp (-d * g) := by
  let d := min (1 / 4294967296) (c / 2)
  refine ⟨1 + 8 / c, d, by positivity, by unfold d; positivity, ?_⟩
  intro g
  have hg : 0 ≤ (g : ℝ) := Nat.cast_nonneg g
  have h₁ : d ≤ 1 / 4294967296 := min_le_left _ _
  have h₂ : d ≤ c / 2 := min_le_right _ _
  rw [add_mul, one_mul]
  apply add_le_add
  · rw [Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right h₁ hg]
  calc
    _ ≤ 8 / c * Real.exp (c * g / 2) * Real.exp (-c * g) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith only [Real.add_one_le_exp (c * g / 2)]
    _ ≤ _ := by
      rw [mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_right h₂ hg]

/-- Rounding down costs at most one block in the exponential estimate. -/
theorem of_floor {A d : ℝ} (ha : 0 < A) (hd : 0 < d) (x : ℝ) :
    A * Real.exp (-d * (⌊x⌋₊ : ℝ)) ≤ A * Real.exp d * Real.exp (-d * x) := by
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ ha.le
  rw [Real.exp_le_exp]
  linarith only [mul_lt_mul_of_pos_left (Nat.sub_one_lt_floor x) hd]

end FourWalk
