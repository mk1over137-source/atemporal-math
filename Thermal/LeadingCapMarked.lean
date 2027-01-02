/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingCapZeroMass

@[expose] public section

/-!
# Several simultaneous restrictions in a product

Increase each factor on the exceptional set by a multiple of its own
value. With r restricted coordinates the resulting product dominates
the original one by the r-th power of this multiple. The choice of
the restricted coordinates may depend on the configuration.
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Cap


variable {n r : ℕ} {ν : Measure Circle} {I : Fin n → Set Circle}
  {E : Set (Fin n → Circle)} {f : Fin n → Circle → ℝ} {M L R : ℝ}

private def amplify (R : ℝ) (I : Set Circle) (f : Circle → ℝ) (z : Circle) : ℝ :=
  f z + R⁻¹ * I.indicator f z

private theorem amplify_point (hR : 0 < R) {S : Set Circle} {p : Circle → ℝ}
    (hp : ∀ z, 0 ≤ p z) (z : Circle) : p z ≤ amplify R S p z :=
  le_add_of_nonneg_right (mul_nonneg (inv_pos.mpr hR).le
    (Set.indicator_nonneg (fun z _ => hp z) z))

private theorem amplify_product (hR : 0 < R) (hf : ∀ i z, 0 ≤ f i z)
    {x : Fin n → Circle} {s : Finset (Fin n)} (h : ∀ i ∈ s, x i ∈ I i) :
    (∏ i, f i (x i)) ≤ R ^ s.card * ∏ i, amplify R (I i) (f i) (x i) := by
  have hu (i : Fin n) : f i (x i) ≤
      (if i ∈ s then R else 1) * amplify R (I i) (f i) (x i) := by
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi, amplify, Set.indicator_of_mem (h i hi), mul_add, ← mul_assoc,
        mul_inv_cancel₀ hR.ne', one_mul]
      exact le_add_of_nonneg_left (mul_nonneg hR.le (hf _ _))
    rw [ite_eq_right hi, one_mul]
    exact amplify_point hR (hf i) (x i)
  have ht := Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => hf i (x i)) fun i _ => hu i
  rwa [Finset.prod_mul_distrib, Finset.prod_ite_mem _ s (fun _ => R), Finset.univ_inter,
    Finset.prod_const] at ht

private theorem amplify_bound (hR : 0 < R) {S : Set Circle} {p : Circle → ℝ}
    (hS : MeasurableSet S) (hi : Integrable p ν) (hm : (∫ z, p z ∂ν) ≤ M)
    (hl : (∫ z in S, p z ∂ν) ≤ L * R) :
    Integrable (amplify R S p) ν ∧ (∫ z, amplify R S p z ∂ν) ≤ M + L := by
  have hj := (hi.indicator hS).const_mul R⁻¹
  refine ⟨hi.add hj, ?_⟩
  unfold amplify
  rw [integral_add hi hj, integral_const_mul, integral_indicator hS]
  exact add_le_add hm ((mul_le_mul_of_nonneg_left hl (inv_pos.mpr hR).le).trans_eq
    (by field_simp))

theorem several_marks [SigmaFinite ν] (hE : MeasurableSet E)
    (hw : ∀ x ∈ E, ∃ s : Finset (Fin n), s.card = r ∧ ∀ i ∈ s, x i ∈ I i)
    (hI : ∀ i, MeasurableSet (I i)) (hf : ∀ i z, 0 ≤ f i z) (hi : ∀ i, Integrable (f i) ν)
    (hR : 0 < R) (hm : ∀ i, (∫ z, f i z ∂ν) ≤ M)
    (hl : ∀ i, (∫ z in I i, f i z ∂ν) ≤ L * R) :
    (∫ x in E, ∏ i, f i (x i) ∂Measure.pi fun _ => ν) ≤ R ^ r * (M + L) ^ n := by
  let F i := amplify R (I i) (f i)
  have hv (i) := amplify_bound hR (hI i) (hi i) (hm i) (hl i)
  have hn (i z) : 0 ≤ F i z := (hf i z).trans (amplify_point hR (hf i) z)
  have hu := (Integrable.fintype_prod (μ := fun _ => ν)
    (f := F) fun i => (hv i).1).const_mul (R ^ r)
  calc
    _ ≤ ∫ x in E, R ^ r * ∏ i, F i (x i) ∂Measure.pi fun _ => ν := by
      refine setIntegral_mono_on (Integrable.fintype_prod hi).integrableOn
        hu.integrableOn hE ?_
      intro x hx
      obtain ⟨s, rfl, hs⟩ := hw x hx
      exact amplify_product hR hf hs
    _ ≤ ∫ x, R ^ r * ∏ i, F i (x i) ∂Measure.pi fun _ => ν :=
      setIntegral_le_integral hu (ae_of_all _ fun x =>
        mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => hn _ _))
    _ ≤ _ := by
      rw [integral_const_mul, integral_fintype_prod_eq_prod F]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have ht := Finset.prod_le_prod₀ (s := Finset.univ)
        (fun i _ => integral_nonneg (hn i)) fun i _ => (hv i).2
      rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at ht

end Thermal.Stability.Rate.Leading.Cap
