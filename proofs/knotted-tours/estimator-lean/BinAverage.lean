/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Second-order variance coefficient of the equal-bin projection -/

namespace DensityEstimate
noncomputable section
open Finset

/-- Variance coefficient for the ordered bin pairs. The last term
accounts for the half-square within each of the M diagonal bins. -/
def binAlpha (M : ℕ) (ε : ℝ) : ℝ :=
  ((∑ j ∈ range M, ∑ i ∈ range j,
    (1/2 + (ε - 1) / (2*M) * ((j : ℝ) - i)) ^ 2) +
    (M : ℝ)/2 * (1/2 + (ε - 1) / (6*M)) ^ 2) / (M : ℝ)^2

private theorem row (a b : ℝ) (j : ℕ) :
    (∑ i ∈ range j, (a + b * ((j : ℝ) - i)) ^ 2) =
      j * a^2 + a*b*j*(j+1) + b^2*j*(j+1)*(2*j+1)/6 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ']
    simp only [Nat.cast_succ, add_sub_add_right_eq_sub, Nat.cast_zero, sub_zero]
    rw [ih]
    ring

private theorem pairs (a b : ℝ) (M : ℕ) :
    (∑ j ∈ range M, ∑ i ∈ range j, (a + b * ((j : ℝ) - i)) ^ 2) =
      a^2*M*(M-1)/2 + a*b*M*(M-1)*(M+1)/3 + b^2*M^2*(M^2-1)/12 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, ih, row, Nat.cast_succ]
    ring

/-- The exact coefficient for the antisymmetric petal model. -/
theorem binAlpha_petal {M : ℕ} (hM : 0 < M) :
    binAlpha M (-1) = 1/24 - (3*(M : ℝ) - 2) / (36*M^3) := by
  unfold binAlpha
  rw [pairs]
  have hm : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  field_simp
  ring

/-- The symmetric grid coefficient is independent of the bin count. -/
theorem binAlpha_grid {M : ℕ} (hM : 0 < M) : binAlpha M 1 = 1/8 := by
  unfold binAlpha
  rw [pairs]
  have hm : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  field_simp
  ring

end

end DensityEstimate
