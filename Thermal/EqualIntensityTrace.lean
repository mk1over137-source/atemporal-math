/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.EqualRational
public import Thermal.EqualIntensityAndr

@[expose] public section

/-!
# The one-point trace of the rational circular ensemble
-/

open MeasureTheory
open scoped ComplexConjugate Real

noncomputable section

namespace Thermal.Rational

open Mobius

variable {n : ℕ}

/-- Summed marginal, of mass `n` for angle measure of mass `2π`. -/
def profile (a : Fin n → ℂ) (z : Circle) : ℝ := (∑ i, K (a i) z) / (2 * π)

/-- Unnormalized squared Vandermonde with the rational weight. -/
def weight (a : Fin n → ℂ) (x : Fin n → Circle) : ℝ :=
  chordProduct x ^ 2 * ∏ i, ∏ j, (‖1 - a j * (x i : ℂ)‖^2)⁻¹

variable {a : Fin n → ℂ}

theorem profile_continuous (ha : ∀ i, ‖a i‖ < 1) : Continuous (profile a) :=
  (continuous_finsetSum _ fun i _ => K_continuous (ha i)).div_const _

theorem profile_nonneg (ha : ∀ i, ‖a i‖ < 1) (z : Circle) : 0 ≤ profile a z :=
  div_nonneg (Finset.sum_nonneg fun i _ => (K_pos (ha i) z).le) Real.two_pi_pos.le

private theorem basis_norm (ha : ∀ i, ‖a i‖ < 1) (i : Fin n) (z : Circle) :
    ‖basis a i z‖ = ‖1 - a i * (z : ℂ)‖⁻¹ := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rw [basis_zero, norm_inv]
    | succ i =>
      rw [basis_succ, norm_mul, norm_mul, norm_inv, norm_numerator,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr (denominator (ha 0) (Circle.norm_coe z).le)),
        one_mul]
      exact ih (fun j => ha j.succ) i

variable (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real Set.univ = 2 * π)
include hν

private theorem diagonal_test (ha : ∀ i, ‖a i‖ < 1) (h : Circle → ℝ) (i : Fin n) :
    (∫ z : Circle, conj (basis a i z) * basis a i z * (h z : ℂ) ∂ν) =
    (∫ z : Circle, conj (basis a i z) * basis a i z ∂ν) *
      (((∫ z, K (a i) z * h z ∂ν) / (2 * π) : ℝ) : ℂ) := by
  have he (z : Circle) :
      conj (basis a i z) * basis a i z * (h z : ℂ) =
      (((1 - ‖a i‖ ^ 2)⁻¹ * (K (a i) z * h z) : ℝ) : ℂ) := by
    rw [Complex.conj_mul', basis_norm ha, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      inv_pow, K, div_eq_mul_inv, ← mul_assoc _ _ (h z), ← mul_assoc,
      inv_mul_cancel₀ (numerator (ha i)).ne', one_mul]
  rw [moments ν a ha, ite_eq_left rfl, hν]
  simp_rw [he]
  rw [integral_complex_ofReal, integral_const_mul, ← Complex.ofReal_mul,
    mul_comm (2 * π), mul_assoc, mul_div_cancel₀ _ Real.two_pi_pos.ne']

/-- The one-body trace of the normalized determinant is the prescribed profile. -/
theorem weight_test (ha : ∀ i, ‖a i‖ < 1) (h : Circle → ℝ) (hh : Continuous h) :
    (∫ x, weight a x * (∑ i, h (x i)) ∂Measure.pi (fun _ : Fin n => ν)) =
      (∫ x, weight a x ∂Measure.pi (fun _ : Fin n => ν)) * ∫ z, profile a z * h z ∂ν := by
  have ho (i j : Fin n) (hij : i ≠ j) :
      (∫ z : Circle, conj (basis a i z) * basis a j z ∂ν) = 0 := by
    rw [moments ν a ha, ite_eq_right hij]
  have hdet := insertion (f := fun i z => basis a i z) (basis_continuous a ha) hh ho
    (u := fun i => (∫ z, K (a i) z * h z ∂ν) / (2 * π)) (diagonal_test ν hν ha h)
  have hsum : (∫ z, profile a z * h z ∂ν) =
      ∑ i, (∫ z, K (a i) z * h z ∂ν) / (2 * π) := by
    simp only [profile, div_mul_eq_mul_div, Finset.sum_mul]
    rw [integral_div, integral_finsetSum (f := fun i z => K (a i) z * h z) _ (fun i _ =>
      ((K_continuous (ha i)).mul hh).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)), Finset.sum_div]
  have hf : ‖factor a‖^2 ≠ 0 := by
    apply left_ne_zero_of_mul
    exact (factor_norm a (fun i => (ha i).le)).trans_ne (product_ne_zero a ha)
  apply mul_left_cancel₀ hf
  simp only [basis_square a ha, mul_assoc (‖factor a‖^2)] at hdet
  rw [integral_const_mul, integral_const_mul, mul_assoc, ← hsum] at hdet
  exact hdet

end Thermal.Rational
