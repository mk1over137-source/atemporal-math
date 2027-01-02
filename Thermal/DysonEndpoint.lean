/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.Weighted
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

/-!
# The circular Dyson integral at exponent two

Expand the transposed Vandermonde determinant. Translation invariance gives
orthogonality of individual modes. Each surviving diagonal contributes one
copy of the full product mass.
-/

open MeasureTheory Matrix
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Dyson

variable {n : ℕ}

/-- Fourier orthogonality in unnormalised Haar measure. -/
theorem mixed_moment (ν : Measure Circle) [ν.IsHaarMeasure] (a b : ℕ) :
    (∫ z, conj ((z : ℂ) ^ a) * (z : ℂ) ^ b ∂ν) =
      if a = b then (ν.real Set.univ : ℂ) else 0 := by
  by_cases h : a = b
  · subst b
    have hu (z : Circle) : conj ((z : ℂ) ^ a) * (z : ℂ) ^ a = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, Circle.norm_coe]
      simp
    simp_rw [hu]
    simp [Complex.real_smul]
  · have h0 := Weighted.pairing_orthogonal ν 0
      (MvPolynomial.isHomogeneous_X_pow (0 : Fin 1) a)
      (MvPolynomial.isHomogeneous_X_pow (0 : Fin 1) b) h
    have he := integral_fintype_prod_eq_prod (μ := fun _ : Fin 1 => ν)
      (fun _ (z : Circle) => conj ((z : ℂ) ^ a) * (z : ℂ) ^ b)
    simp only [Fin.prod_univ_one] at he
    rw [ite_eq_right h, ← he]
    simpa only [Weighted.pairing, mul_zero, Real.rpow_zero, Complex.ofReal_one, one_mul,
      map_pow, MvPolynomial.eval_X] using h0

/-- One signed monomial in the transposed determinant expansion. -/
def term (σ : Equiv.Perm (Fin n)) (z : Fin n → Circle) : ℂ :=
  (↑(Equiv.Perm.sign σ) : ℤ) * ∏ i, (z i : ℂ) ^ (σ i).val

private theorem term_continuous (σ : Equiv.Perm (Fin n)) : Continuous (term σ) := by
  unfold term
  exact continuous_const.mul (continuous_finsetProd _ fun i _ =>
    (continuous_subtypeVal.comp (continuous_apply i)).pow _)

theorem chord_square (z : Fin n → Circle) :
    ((chordProduct z ^ 2 : ℝ) : ℂ) =
      ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n), conj (term σ z) * term τ z := by
  let v := fun i => (z i : ℂ)
  have hd : (vandermonde v).det = ∑ σ, term σ z := by
    rw [← det_transpose, det_apply']
    simp only [term, transpose_apply, vandermonde_apply, v]
  have hn : chordProduct z = ‖(vandermonde v).det‖ := by
    rw [det_vandermonde, norm_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [norm_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [dist_comm]
    exact Complex.dist_eq (v j) (v i)
  rw [hn, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hd, mul_comm, map_sum,
    Finset.sum_mul]
  simp_rw [Finset.mul_sum]

private theorem moment_term (ν : Measure Circle) [ν.IsHaarMeasure]
    (σ τ : Equiv.Perm (Fin n)) :
    (∫ z, conj (term σ z) * term τ z ∂Measure.pi (fun _ : Fin n => ν)) =
      if σ = τ then (ν.real Set.univ : ℂ) ^ n else 0 := by
  let a : ℂ := (↑(Equiv.Perm.sign σ) : ℤ)
  let b : ℂ := (↑(Equiv.Perm.sign τ) : ℤ)
  let f := fun i (z : Circle) => conj ((z : ℂ) ^ (σ i).val) * (z : ℂ) ^ (τ i).val
  have he (z : Fin n → Circle) :
      conj (term σ z) * term τ z = (conj a * b) * ∏ i, f i (z i) := by
    unfold term f a b
    rw [map_mul, map_prod, Finset.prod_mul_distrib]
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_fintype_prod_eq_prod f]
  unfold f
  simp_rw [mixed_moment]
  by_cases h : σ = τ
  · subst τ
    have hunit : conj a * a = 1 := by
      unfold a
      rw [map_intCast, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
      simp
    change conj a * a * _ = _
    rw [hunit]
    simp
  · obtain ⟨i, hi⟩ : ∃ i, σ i ≠ τ i := not_forall.mp (fun heq => h (Equiv.ext heq))
    rw [ite_eq_right h, Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
    exact ite_eq_right (fun e => hi (Fin.ext e))

/-- The exact Dyson mass for arbitrary particle count at the threshold. -/
theorem square_integral (ν : Measure Circle) [ν.IsHaarMeasure] (n : ℕ) :
    (∫ z, chordProduct z ^ 2 ∂Measure.pi (fun _ : Fin n => ν)) =
      (n.factorial : ℝ) * ν.real Set.univ ^ n := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow]
  simp_rw [chord_square]
  have hi (σ τ : Equiv.Perm (Fin n)) : Integrable (fun z => conj (term σ z) * term τ z)
      (Measure.pi (fun _ : Fin n => ν)) :=
    ((term_continuous σ).conj.mul (term_continuous τ)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp_rw [integral_finsetSum _ (fun _ _ => hi _ _), moment_term]
  simp [Fintype.card_perm]

end Thermal.Dyson
