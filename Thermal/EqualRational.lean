/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.EqualRationalFactor
public import Thermal.EqualRationalIntegral

@[expose] public section

/-!
# Mass of the rational circular ensemble at exponent two
-/

open MeasureTheory

noncomputable section

namespace Thermal.Rational

open Matrix _root_.Polynomial Mobius
open scoped ComplexConjugate Real

variable {n : ℕ}

private theorem basis_poly (a : Fin n → ℂ) (ha : ∀ i, ‖a i‖ < 1)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (j : Fin n) :
    basis a j z = (∏ i, (1 - a i * z)⁻¹) * (polys a j).eval z := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    cases j using Fin.cases with
    | zero =>
      rw [basis_zero, polys_zero, Polynomial.eval_prod, Finset.prod_inv_distrib, mul_assoc]
      simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
      rw [inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr (fun j _ => denominator (ha j.succ) hz)),
        mul_one]
    | succ j =>
      rw [basis_succ, polys_succ, eval_mul, eval_sub, eval_X, eval_C,
        ih (Fin.tail a) (fun k => ha k.succ) j]
      simp only [Fin.tail]
      ring

theorem basis_square (a : Fin n → ℂ) (ha : ∀ i, ‖a i‖ < 1) (x : Fin n → Circle) :
    ‖(Matrix.of fun i j => basis a j (x i)).det‖^2 =
      ‖factor a‖^2 * (chordProduct x ^ 2 * ∏ i, ∏ j, (‖1 - a j * (x i : ℂ)‖^2)⁻¹) := by
  let v := fun i => (x i : ℂ)
  have hn : chordProduct x = ‖(vandermonde v).det‖ := by
    rw [det_vandermonde, norm_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [norm_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [dist_comm]
    exact Complex.dist_eq (v j) (v i)
  have hb (i j : Fin n) := basis_poly a ha (v i) (Circle.norm_coe (x i)).le j
  change ‖(Matrix.of fun i j => basis a j (v i)).det‖^2 = _
  simp_rw [hb]
  have hd := Matrix.det_mul_column (fun i => ∏ j, (1 - a j * v i)⁻¹)
    (Matrix.of (fun i j => (polys a j).eval (v i)))
  simp only [of_apply] at hd
  rw [hd, polys_det, hn]
  simp only [norm_mul, norm_prod, norm_inv, mul_pow, ← Finset.prod_pow, inv_pow, v]
  ring

/-- The rational circular ensemble has this exact mass, including when
parameters coincide. The coefficient determinant is evaluated at a separate
set of auxiliary nodes, so the parameters themselves can have multiplicity. -/
theorem integral (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real Set.univ = 2 * π)
    (a : Fin n → ℂ) (ha : ∀ i, ‖a i‖ < 1) :
    (∫ x, chordProduct x ^ 2 * (∏ i, ∏ j, (‖1 - a j * (x i : ℂ)‖^2)⁻¹)
      ∂Measure.pi (fun _ : Fin n => ν)) =
    (2 * π)^n * (n.factorial : ℝ) * (∏ i, ∏ j, ‖1 - a i * conj (a j)‖)⁻¹ := by
  have hi (i j : Fin n) : Integrable (fun z : Circle => conj (basis a i z) * basis a j z) ν :=
    ((basis_continuous a ha i).conj.mul (basis_continuous a ha j)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h := andreief (ν := ν) (f := fun j z => basis a j z)
    (r := fun i => ν.real Set.univ * (1 - ‖a i‖ ^ 2)⁻¹) hi (moments ν a ha)
  simp_rw [basis_square a ha] at h
  rw [integral_const_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, hν, Finset.prod_inv_distrib] at h
  have hs : (∏ i, (1 - ‖a i‖^2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => (numerator (ha i)).ne'
  rw [← div_eq_mul_inv, eq_div_iff (product_ne_zero a ha), ← factor_norm a (fun i => (ha i).le),
    ← mul_assoc,
    mul_comm _ (‖factor a‖^2), h, mul_assoc, mul_assoc, inv_mul_cancel₀ hs, mul_one, mul_comm]

end Thermal.Rational
