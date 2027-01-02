/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.EqualRationalIntegral

@[expose] public section

/-!
# One-coordinate insertion in an orthogonal determinant
-/

open MeasureTheory
open scoped ComplexConjugate Real

noncomputable section

namespace Thermal.Rational

variable {n : ℕ} {ν : Measure Circle} {f : Fin n → Circle → ℂ}
    {h : Circle → ℝ} {u : Fin n → ℝ}

private theorem product_marked
    (ho : ∀ i j, i ≠ j → (∫ z, conj (f i z) * f j z ∂ν) = 0)
    (hd : ∀ i, (∫ z, conj (f i z) * f i z * (h z : ℂ) ∂ν) =
      (∫ z, conj (f i z) * f i z ∂ν) * (u i : ℂ))
    (σ τ : Equiv.Perm (Fin n)) (k : Fin n) :
    (∏ i, ∫ z, conj (f (σ i) z) * f (τ i) z * (if i = k then (h z : ℂ) else 1) ∂ν) =
      (∏ i, ∫ z, conj (f (σ i) z) * f (τ i) z ∂ν) * (u (σ k) : ℂ) := by
  by_cases e : σ k = τ k
  · have hu : (u (σ k) : ℂ) = ∏ i, if i = k then (u (σ i) : ℂ) else 1 := by simp
    rw [hu, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i = k
    · subst i
      simp only [ite_true, ← e, hd]
    · simp [hi]
  · let i := σ.symm (τ k)
    have hei : σ i = τ k := σ.apply_symm_apply _
    have hi : i ≠ k := fun he => e (he ▸ hei)
    have hσ : σ i ≠ τ i := fun he => hi (τ.injective (he.symm.trans hei))
    rw [Finset.prod_eq_zero (Finset.mem_univ i),
      Finset.prod_eq_zero (Finset.mem_univ i) (ho _ _ hσ), zero_mul]
    simp [hi, ho _ _ hσ]

private theorem term_marked [SigmaFinite ν]
    (ho : ∀ i j, i ≠ j → (∫ z, conj (f i z) * f j z ∂ν) = 0)
    (hd : ∀ i, (∫ z, conj (f i z) * f i z * (h z : ℂ) ∂ν) =
      (∫ z, conj (f i z) * f i z ∂ν) * (u i : ℂ))
    (σ τ : Equiv.Perm (Fin n)) (k : Fin n) :
    (∫ x, conj (term f σ x) * term f τ x * (h (x k) : ℂ)
      ∂Measure.pi (fun _ : Fin n => ν)) =
    (∫ x, conj (term f σ x) * term f τ x ∂Measure.pi (fun _ : Fin n => ν)) *
      (u (σ k) : ℂ) := by
  have hw (x : Fin n → Circle) :
      (h (x k) : ℂ) = ∏ i, if i = k then (h (x i) : ℂ) else 1 := by simp
  simp_rw [term_product, hw, mul_assoc (_ * _) (∏ _ : Fin n, _) _, ← Finset.prod_mul_distrib]
  rw [integral_const_mul, integral_const_mul,
    integral_fintype_prod_eq_prod (fun i z =>
      conj (f (σ i) z) * f (τ i) z * if i = k then (h z : ℂ) else 1),
    integral_fintype_prod_eq_prod (fun i z => conj (f (σ i) z) * f (τ i) z),
    product_marked ho hd, ← mul_assoc (_ * _) (∏ _ : Fin n, _) _]

variable [IsFiniteMeasure ν]

private theorem integral_terms (hf : ∀ i, Continuous (f i))
    {g : (Fin n → Circle) → ℂ} (hg : Continuous g) :
    (∫ x, (‖(Matrix.of fun i j => f j (x i)).det‖^2 : ℝ) * g x
      ∂Measure.pi (fun _ : Fin n => ν)) =
    ∑ σ : Equiv.Perm (Fin n), ∑ τ, ∫ x, conj (term f σ x) * term f τ x * g x
      ∂Measure.pi (fun _ : Fin n => ν) := by
  have ht (σ : Equiv.Perm (Fin n)) : Continuous (term f σ) :=
    continuous_const.mul (continuous_finsetProd _ fun i _ => (hf (σ i)).comp (continuous_apply i))
  have hi (σ τ : Equiv.Perm (Fin n)) :
      Integrable (fun x => conj (term f σ x) * term f τ x * g x)
        (Measure.pi (fun _ : Fin n => ν)) :=
    (((ht σ).conj.mul (ht τ)).mul hg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [square_terms, Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp_rw [integral_finsetSum _ (fun _ _ => hi _ _)]

/-- A linear statistic under the squared determinant equals its diagonal trace
times the unmarked mass. No division by a norm or by the mass is needed. -/
theorem insertion (hf : ∀ i, Continuous (f i)) (hh : Continuous h)
    (ho : ∀ i j, i ≠ j → (∫ z, conj (f i z) * f j z ∂ν) = 0)
    (hd : ∀ i, (∫ z, conj (f i z) * f i z * (h z : ℂ) ∂ν) =
      (∫ z, conj (f i z) * f i z ∂ν) * (u i : ℂ)) :
    (∫ x, ‖(Matrix.of fun i j => f j (x i)).det‖^2 * (∑ k, h (x k))
      ∂Measure.pi (fun _ : Fin n => ν)) =
    (∫ x, ‖(Matrix.of fun i j => f j (x i)).det‖^2 ∂Measure.pi (fun _ : Fin n => ν)) *
      ∑ i, u i := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, ← integral_complex_ofReal, ← integral_complex_ofReal]
  have h0 := integral_terms (ν := ν) hf (g := fun _ => 1) continuous_const
  simp only [mul_one] at h0
  simp only [Complex.ofReal_mul, Complex.ofReal_sum]
  have hg : Continuous (fun x : Fin n → Circle => ∑ k, (h (x k) : ℂ)) := by fun_prop
  rw [integral_terms hf hg, h0]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  have hi (k : Fin n) : Integrable (fun x => conj (term f σ x) * term f τ x * (h (x k) : ℂ))
      (Measure.pi (fun _ : Fin n => ν)) := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    unfold term
    fun_prop
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun k _ => hi k)]
  simp_rw [term_marked ho hd, ← Finset.mul_sum, Equiv.sum_comp σ (fun i => (u i : ℂ))]

end Thermal.Rational
