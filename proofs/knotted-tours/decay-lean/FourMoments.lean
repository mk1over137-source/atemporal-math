/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import FourBase
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Second and fourth moments of a sum of fair bit differences -/

namespace FourWalk
open Finset
open scoped BigOperators

/-- Decompose the uniform sample into its tail and the independent first pair. -/
theorem walk_step (m : ℕ) (f : ℝ → ℝ) :
    (𝔼 w : Sample (m+1), f (walk w)) =
      𝔼 w : Sample m, 𝔼 b : Pair, f (walk w + delta b) := by
  let e : Sample m × Pair ≃ Sample (m+1) :=
    (Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ => Pair))
  symm
  rw [← expect_product', univ_product_univ]
  apply Fintype.expect_equiv e
  intro z
  simp only [e, Equiv.trans_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
    Fin.consEquiv_apply, walk, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [add_comm]

private theorem pair_two (x : ℝ) : (𝔼 b : Pair, (x + delta b)^2) = x^2 + 1/2 := by
  simp [Fintype.expect_eq_sum_div_card, Pair, Fintype.sum_prod_type, delta]
  ring

private theorem pair_four (x : ℝ) :
    (𝔼 b : Pair, (x + delta b)^4) = x^4 + 3*x^2 + 1/2 := by
  simp [Fintype.expect_eq_sum_div_card, Pair, Fintype.sum_prod_type, delta]
  ring

theorem walk_two (m : ℕ) : (𝔼 w : Sample m, walk w ^ 2) = (m:ℝ)/2 := by
  induction m with
  | zero => simp [walk]
  | succ m ih =>
    rw [walk_step m (fun x => x^2)]
    simp only [pair_two, expect_add_distrib, Fintype.expect_const, ih, Nat.cast_succ]
    ring

theorem walk_four (m : ℕ) : (𝔼 w : Sample m, walk w ^ 4) ≤ (m:ℝ)^2 := by
  induction m with
  | zero => simp [walk]
  | succ m ih =>
    rw [walk_step m (fun x => x^4)]
    simp only [pair_four, expect_add_distrib, Fintype.expect_const, ← mul_expect, walk_two,
      Nat.cast_succ]
    linarith [Nat.cast_nonneg (α := ℝ) m]

end FourWalk
