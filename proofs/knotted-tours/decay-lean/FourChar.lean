/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import FourBase

/-! # Exact characteristic function of the product of four walks

First sum over the independent increments in one walk. Conditioning on
the other three leaves a power of a squared cosine, including at length zero.
-/

namespace FourWalk
open scoped BigOperators
open Finset

private theorem delta_sum (t : ℝ) :
    (∑ b : Pair, Complex.exp (((2 * t * delta b : ℝ) : ℂ) * Complex.I)) =
      4 * (Real.cos t : ℂ)^2 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, delta, Bool.false_eq_true, ↓reduceIte, sub_self, sub_zero,
    zero_sub, mul_zero, mul_one, mul_neg, Complex.ofReal_zero, Complex.ofReal_neg,
    Complex.sin_zero, Complex.cos_zero, Complex.ofReal_one, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.cos_two_mul, Complex.ofReal_cos]
  ring

/-- Averaging the phase of a single walk gives independent cosine squares. -/
theorem walk_char (m : ℕ) (t : ℝ) :
    (𝔼 w : Sample m, Complex.exp (((2 * t * walk w : ℝ) : ℂ) * Complex.I)) =
      (((Real.cos t ^ 2) ^ m : ℝ) : ℂ) := by
  rw [Fintype.expect_eq_sum_div_card]
  simp only [walk, mul_sum, Complex.ofReal_sum, sum_mul, Complex.exp_sum]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Pair) =>
    Complex.exp (((2 * t * delta b : ℝ) : ℂ) * Complex.I))]
  simp only [delta_sum, prod_const, card_univ, Fintype.card_fin, Sample, Fintype.card_fun,
    Pair, Fintype.card_prod, Fintype.card_bool, Nat.cast_pow, Nat.cast_mul,
    Complex.ofReal_pow]
  rw [show ((2:ℕ):ℂ) * (↑(2:ℕ)) = 4 by norm_num, mul_pow]
  field_simp

private theorem char_integral (m : ℕ) (u : ℝ) :
    (𝔼 w : Quad m, Complex.exp (((2 * Real.pi * u * product w : ℝ) : ℂ) * Complex.I)) =
      ((𝔼 v : Sample m × Sample m × Sample m,
        (Real.cos (Real.pi * u * walk v.1 * walk v.2.1 * walk v.2.2) ^ 2) ^ m : ℝ) : ℂ) := by
  unfold Quad
  rw [← univ_product_univ, expect_product, expect_comm]
  simp_rw [Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_natCast]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  rw [← Fintype.expect_eq_sum_div_card, ← walk_char]
  refine expect_congr rfl fun w _ => ?_
  unfold product
  dsimp only
  ring_nf

/-- Closed expression for the average in terms of the other three walks. -/
theorem T_eq_cos (m : ℕ) (u : ℝ) :
    T m u = 𝔼 v : Sample m × Sample m × Sample m,
      (Real.cos (Real.pi * u * walk v.1 * walk v.2.1 * walk v.2.2) ^ 2) ^ m := by
  have he := congrArg Complex.re (char_integral m u)
  rw [Complex.ofReal_re, Fintype.expect_eq_sum_div_card, Complex.div_natCast_re,
    Complex.re_sum] at he
  simpa only [T, Fintype.expect_eq_sum_div_card, Complex.exp_ofReal_mul_I_re] using he

theorem T_nonneg (m : ℕ) (u : ℝ) : 0 ≤ T m u := by
  rw [T_eq_cos]
  exact expect_nonneg fun _ _ => pow_nonneg (sq_nonneg _) _

theorem char_eq (m : ℕ) (u : ℝ) :
    (𝔼 w : Quad m, Complex.exp (((2 * Real.pi * u * product w : ℝ) : ℂ) * Complex.I)) =
      (T m u : ℂ) := by
  rw [T_eq_cos, char_integral]

end FourWalk
