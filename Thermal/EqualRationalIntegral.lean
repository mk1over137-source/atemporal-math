/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.DysonEndpoint

@[expose] public section

/-!
# Integral of the square of an orthogonal evaluation determinant
-/

open MeasureTheory

noncomputable section

namespace Thermal.Rational

open Matrix
open scoped ComplexConjugate

variable {n : ℕ} {ν : Measure Circle} [SigmaFinite ν]
    {f : Fin n → Circle → ℂ} {d : Fin n → ℂ}

/-- Signed term in the evaluation determinant, arranged for a product integral. -/
def term (f : Fin n → Circle → ℂ) (σ : Equiv.Perm (Fin n)) (z : Fin n → Circle) : ℂ :=
  (↑(Equiv.Perm.sign σ) : ℤ) * ∏ i, f (σ i) (z i)

theorem term_product (σ τ : Equiv.Perm (Fin n)) (z : Fin n → Circle) :
    conj (term f σ z) * term f τ z =
      (conj ((↑(Equiv.Perm.sign σ) : ℤ) : ℂ) * (↑(Equiv.Perm.sign τ) : ℤ)) *
        ∏ i, conj (f (σ i) (z i)) * f (τ i) (z i) := by
  unfold term
  rw [map_mul, map_prod, Finset.prod_mul_distrib]
  ring

private theorem term_integral
    (h : ∀ i j, (∫ z, conj (f i z) * f j z ∂ν) = if i = j then d i else 0)
    (σ τ : Equiv.Perm (Fin n)) :
    (∫ z, conj (term f σ z) * term f τ z ∂Measure.pi (fun _ : Fin n => ν)) =
      if σ = τ then ∏ i, d i else 0 := by
  let a : ℂ := (↑(Equiv.Perm.sign σ) : ℤ)
  let g := fun i z => conj (f (σ i) z) * f (τ i) z
  simp_rw [term_product]
  rw [integral_const_mul, integral_fintype_prod_eq_prod g]
  unfold g
  simp_rw [h]
  by_cases hs : σ = τ
  · subst τ
    have hunit : conj a * a = 1 := by
      unfold a
      rw [map_intCast, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
      simp
    change conj a * a * _ = _
    rw [hunit]
    simpa using Equiv.prod_comp σ d
  · obtain ⟨i, hi⟩ : ∃ i, σ i ≠ τ i := not_forall.mp (fun heq => hs (Equiv.ext heq))
    rw [ite_eq_right hs, Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
    exact ite_eq_right hi

theorem square_terms (f : Fin n → Circle → ℂ) (z : Fin n → Circle) :
    ((‖(Matrix.of (fun i j => f j (z i))).det‖ ^ 2 : ℝ) : ℂ) =
      ∑ σ : Equiv.Perm (Fin n), ∑ τ, conj (term f σ z) * term f τ z := by
  have hd : (Matrix.of (fun i j => f j (z i))).det = ∑ σ, term f σ z := by
    rw [← det_transpose, det_apply']
    simp only [term, transpose_apply, of_apply]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hd, mul_comm, map_sum,
    Finset.sum_mul]
  simp_rw [Finset.mul_sum]

/-- Orthogonal case of Andréief's identity, by the signed expansion used for
the circular Dyson integral in `Thermal.Dyson.square_integral`. -/
theorem andreief (hc : ∀ i j, Integrable (fun z => conj (f i z) * f j z) ν) {r : Fin n → ℝ}
    (h : ∀ i j, (∫ z, conj (f i z) * f j z ∂ν) = if i = j then (r i : ℂ) else 0) :
    (∫ z, ‖(Matrix.of (fun i j => f j (z i))).det‖ ^ 2 ∂Measure.pi (fun _ : Fin n => ν)) =
      (n.factorial : ℝ) * ∏ i, r i := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_prod]
  simp_rw [square_terms]
  have hi (σ τ : Equiv.Perm (Fin n)) : Integrable (fun z => conj (term f σ z) * term f τ z)
      (Measure.pi (fun _ : Fin n => ν)) :=
    by
      simp_rw [term_product]
      exact (Integrable.fintype_prod (μ := fun _ => ν)
        (f := fun i z => conj (f (σ i) z) * f (τ i) z) (fun i => hc _ _)).const_mul _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp_rw [integral_finsetSum _ (fun _ _ => hi _ _), term_integral h]
  simp [Fintype.card_perm]

end Thermal.Rational
