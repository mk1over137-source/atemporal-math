/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import FourBase
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith

/-! # Fewer than half the groups fail outside an exponentially small event

Each independent group contributes a factor two on failure and one half
on success. Their product dominates the indicator of at least half failing. -/

namespace FourWalk

open Finset
open scoped BigOperators

private noncomputable def weight (b : Bool) : ℝ := (if b then 4 else 1) / 2

private theorem weight_nonneg (b : Bool) : 0 ≤ weight b := by
  cases b <;> norm_num [weight]

private theorem dominate {g : ℕ} (b : Fin g → Bool) :
    (if g ≤ 2 * (univ.filter fun i => b i).card then (1:ℝ) else 0) ≤ ∏ i, weight (b i) := by
  split
  · rename_i h
    unfold weight
    rw [prod_div_distrib,← prod_filter,prod_const,prod_const,card_univ,Fintype.card_fin,
      show (4:ℝ) = 2^2 by norm_num,←pow_mul]
    exact (one_le_div (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) h)
  · exact prod_nonneg fun i _ => weight_nonneg _

variable {g : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]

private theorem weight_mean (b : Ω → Bool) (h : (𝔼 w, if b w then (1:ℝ) else 0) ≤ 1/8) :
    (𝔼 w, weight (b w)) ≤ 11/16 := by
  have e (a : Bool) : weight a = 1/2 + 3/2 * (if a then 1 else 0) := by
    cases a <;> norm_num [weight]
  simp only [e,expect_add_distrib,← mul_expect,expect_const univ_nonempty]
  linarith only [h]

/-- Independent group failures may have different laws, each of mass at most 1/8. -/
theorem failures (bad : Fin g → Ω → Bool)
    (h : ∀ i, (𝔼 w, if bad i w then (1:ℝ) else 0) ≤ 1/8) :
    (𝔼 w : Fin g → Ω,
      if g ≤ 2 * (univ.filter fun i => bad i (w i)).card then (1:ℝ) else 0) ≤ (11/16:ℝ)^g := by
  let f (i : Fin g) (w : Ω) := weight (bad i w)
  calc
    _ ≤ 𝔼 w : Fin g → Ω, ∏ i, f i (w i) :=
      expect_le_expect fun w _ => dominate (fun i => bad i (w i))
    _ = ∏ i, 𝔼 w, f i w := by
      simp only [Fintype.expect_eq_sum_div_card, prod_div_distrib, prod_const, card_univ,
        Fintype.card_fun, Nat.cast_pow, Fintype.prod_sum (κ := fun _ => Ω) f]
    _ ≤ ∏ _ : Fin g, (11/16:ℝ) :=
      prod_le_prod₀ (fun i _ => expect_nonneg fun w _ => weight_nonneg (bad i w))
        (fun i _ => weight_mean (bad i) (h i))
    _ = _ := by rw [prod_const,card_univ,Fintype.card_fin]

end FourWalk
