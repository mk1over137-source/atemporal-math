/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! # Exponential moments of a finite variable with bounded range -/

namespace ExchangeMinor

open Finset Real
open scoped BigOperators

variable {ι : Type*} {s : Finset ι}

private theorem exp_average (hs : s.Nonempty) (f : ι → ℝ) :
    exp (𝔼 i ∈ s, f i) ≤ 𝔼 i ∈ s, exp (f i) := by
  let a := 𝔼 i ∈ s, f i
  calc
    _ = exp a * (𝔼 i ∈ s, (f i - a + 1)) := by
      rw [expect_add_distrib,expect_sub_distrib,expect_const hs,expect_const hs]
      simp [a]
    _ ≤ _ := by
      rw [mul_expect]
      apply expect_le_expect
      intro i _
      refine (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos a).le).trans ?_
      rw [← exp_add,add_sub_cancel]

private theorem double_exp (s : Finset ι) (f : ι → ℝ) :
    (𝔼 i ∈ s, 𝔼 j ∈ s, exp (f j - f i)) = 𝔼 i ∈ s, 𝔼 j ∈ s, cosh (f j - f i) := by
  have eq (i j : ι) : cosh (f j - f i) =
      (exp (f j - f i) + exp (f i - f j)) * (1/2) := by
    rw [cosh_eq, neg_sub]
    ring
  simp_rw [eq, ← expect_mul, expect_add_distrib]
  rw [expect_comm s s (fun i j => exp (f i - f j))]
  ring

/-- Symmetrize against an independent copy and use the cosh bound. -/
theorem finite_moment (hs : s.Nonempty) (f : ι → ℝ) {b : ℝ}
    (h : ∀ i ∈ s, ∀ j ∈ s, |f i - f j| ≤ b) (t : ℝ) :
    (𝔼 i ∈ s, exp (-(t * f i))) ≤ exp ((t*b)^2 / 2 - t * (𝔼 i ∈ s, f i)) := by
  rw [exp_sub, le_div_iff₀ (exp_pos _),expect_mul]
  calc
    _ ≤ (𝔼 i ∈ s, 𝔼 j ∈ s, exp (t * f j - t * f i)) := by
      apply expect_le_expect
      intro i _
      convert exp_average hs (fun j => t * f j - t * f i) using 1
      rw [← exp_add,expect_sub_distrib,expect_const hs,← mul_expect]
      congr 1
      ring
    _ ≤ _ := by
      rw [double_exp s (fun i => t * f i)]
      refine expect_le hs fun i hi => expect_le hs fun j hj => ?_
      apply (cosh_le_exp_half_sq _).trans
      rw [exp_le_exp,← mul_sub,mul_pow,mul_pow]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((h j hj i hi).trans (le_abs_self _)))
          (sq_nonneg _)) (by norm_num)

end ExchangeMinor
