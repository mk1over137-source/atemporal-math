/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Summing a finite array from its level counts

Use every positive integer scale and a summable majorant for the level
contributions. No containment between exceptional sets is needed.
-/
namespace SharpTour
open Finset
noncomputable section

variable {D H : ℝ}

private theorem staircase (hD : 0 ≤ D) {x : ℝ} (hx : x ≤ D) (J : ℕ) :
    x ≤ D / (J+1:ℝ)^16 + ∑ i ∈ range J,
      if D / (i+2:ℝ)^16 < x then D / (i+1:ℝ)^16 else 0 := by
  induction J with
  | zero => simpa
  | succ J ih =>
    rw [sum_range_succ, Nat.cast_succ, add_assoc (J:ℝ), one_add_one_eq_two]
    split
    · have hp : 0 ≤ D / (J+2:ℝ)^16 := by positivity
      linarith
    · have hsum : 0 ≤ ∑ i ∈ range J,
          if D / (i+2:ℝ)^16 < x then D / (i+1:ℝ)^16 else 0 := by
        apply sum_nonneg
        intro i _
        split <;> positivity
      linarith

private theorem layer (hD : 0 ≤ D) (hH : 0 ≤ H) (i : ℕ)
    {c : ℕ} (hc : c ≤ H * (i+2:ℝ)^14) :
    c * (D / (i+1:ℝ)^16) ≤ H * 2^14 * D * (1 / (i+1:ℝ)^2) := by
  have hu : (i+2:ℝ) ≤ 2 * (i+1:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have hs : (c:ℝ) ≤ H * (2 * (i+1:ℝ))^14 := hc.trans (by gcongr)
  refine (mul_le_mul_of_nonneg_right hs (show 0 ≤ D / (i+1:ℝ)^16 by positivity)).trans ?_
  rw [mul_pow]
  have hp : 0 < (i+1:ℝ) := by positivity
  field_simp
  exact le_rfl

private theorem base_term (hD : 0 ≤ D) (Q : ℕ) :
    (Q:ℝ) * (D / (Q+1:ℝ)^16) ≤ D := by
  have hp : 0 < (Q+1:ℝ) := by positivity
  have hq : (Q:ℝ) ≤ (Q+1:ℝ)^16 :=
    (le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ (by simp) (by decide))
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
  gcongr

/-- Uniform cost of a power-14 tail count at inverse sixteenth power levels. -/
def sumCost (D H : ℝ) : ℝ :=
  D + H * 2^14 * D * ∑' i : ℕ, 1 / (i+1:ℝ)^2

theorem sum_levels {Q : ℕ} (f : ℕ → ℝ) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (hf : ∀ i, f i ≤ D)
    (hc : ∀ L : ℕ, 0 < L →
      (#{a ∈ range Q | D / (L:ℝ)^16 < f a} : ℝ) ≤ H * L^14) :
    ∑ a ∈ range Q, f a ≤ sumCost D H := by
  refine (sum_le_sum (s := range Q) (fun a _ => staircase hD (hf a) Q)).trans ?_
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,sum_comm,sumCost]
  apply add_le_add (base_term hD Q)
  have hs : Summable (fun i : ℕ => 1 / (i+1:ℝ)^2) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum (range Q) (fun _ _ => by positivity)) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  apply layer hD hH
  simpa using hc (i+2) (by omega)

end
end SharpTour
