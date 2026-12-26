/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import FourChar
import TrigapFactor

/-! # Characteristic function of independent signed blocks -/

namespace FourWalk

open scoped BigOperators
open Finset

theorem T_neg (m : ℕ) (u : ℝ) : T m (-u) = T m u := by
  simp only [T, mul_neg, neg_mul, Real.cos_neg]

private theorem signed_char (m : ℕ) (u a : ℝ) (ha : a = 1 ∨ a = -1) :
    (𝔼 w : Quad m, Trigap.phase (u * (a * product w))) = (T m u : ℂ) := by
  have h : T m (u * a) = T m u := by
    rcases ha with rfl | rfl <;> simp [T_neg]
  rw [← h, ← char_eq]
  refine expect_congr rfl fun w _ => ?_
  simp only [Trigap.phase, mul_assoc]

/-- Independent blocks contribute identical factors for either choice of sign. -/
theorem block_char {g m : ℕ} (u : ℝ) (a : Fin g → ℝ) (ha : ∀ i, a i = 1 ∨ a i = -1) :
    (𝔼 w : Fin g → Quad m, Trigap.phase (u * ∑ i, a i * product (w i))) =
      (T m u : ℂ) ^ g := by
  let F (i : Fin g) (w : Quad m) := Trigap.phase (u * (a i * product w))
  calc
    _ = 𝔼 w : Fin g → Quad m, ∏ i, F i (w i) := by
      simp only [F, Trigap.phase, mul_sum, Complex.ofReal_sum, sum_mul, Complex.exp_sum]
    _ = ∏ i, 𝔼 w : Quad m, F i w := by
      simp only [Fintype.expect_eq_sum_div_card, prod_div_distrib, prod_const, card_univ,
        Fintype.card_fun, Nat.cast_pow, Fintype.prod_sum (κ := fun _ => Quad m) F]
    _ = _ := by
      have he (i : Fin g) : (𝔼 w, F i w) = (T m u : ℂ) := signed_char m u (a i) (ha i)
      simp only [he, prod_const, card_univ, Fintype.card_fin]

end FourWalk
