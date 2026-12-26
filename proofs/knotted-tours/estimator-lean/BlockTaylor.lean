/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/


import ProjectionBias
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds

/-! # Taylor error after symmetrizing a block -/

namespace DensityEstimate

open Complex

/-- The cosine cancels the odd powers of the first increment. The mixed
error is bounded by the same two pure powers as the two remainders. -/
theorem block_error (x y : ℝ) :
    ‖(Real.cos x : ℂ) * Complex.exp ((y:ℂ) * I) -
      ((1:ℂ) - (x:ℂ)^2/2 + (y:ℂ)*I)‖ ≤ x^4 + y^2 := by
  have hlow : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
  have hcos : ‖((Real.cos x - (1 - x^2/2) : ℝ) : ℂ)‖ ≤ x^4/24 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlow)]
    linarith only [Real.cos_le_one_sub_sq_div_two_add_pow_four x]
  have hmix : ‖((Real.cos x - 1 : ℝ) : ℂ) * (Complex.exp (I * y) - 1)‖ ≤
      x^2/2 * |y| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos
      (sub_nonpos.mpr (Real.cos_le_one x))]
    exact mul_le_mul (by linarith only [hlow]) Real.norm_exp_I_mul_ofReal_sub_one_le
      (norm_nonneg _) (by positivity)
  have hsum := (norm_add_le _ _).trans (add_le_add hcos hmix)
  have h := (norm_add_le _ _).trans (add_le_add hsum (exp_remainder y))
  push_cast at h
  rw [Complex.ofReal_cos]
  rw [mul_comm I (y:ℂ)] at h
  convert h.trans (show x^4/24 + x^2/2 * |y| + y^2/2 ≤ x^4 + y^2 from
    by nlinarith only [sq_nonneg (x^2 - |y|), sq_abs y, sq_nonneg (x^2), sq_nonneg y]) using 2
  ring

end DensityEstimate
