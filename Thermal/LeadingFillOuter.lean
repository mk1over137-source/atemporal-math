/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingFillExit

@[expose] public section

/-!
# Lower estimate on the complement of the support
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Fill


variable {ν : Measure Circle} [ν.IsHaarMeasure] {n : ℕ} {I : Set Circle}
  {u : Circle → ℝ} {a : ℂ} {γ δ B : ℝ}

/-- The missing reference mass. -/
def hole (ν : Measure Circle) (n : ℕ) (I : Set Circle) (a : ℂ) :=
  ∫ z in Iᶜ, nominal n a z ∂ν

theorem hole_nonneg (ν : Measure Circle) (n : ℕ) (I : Set Circle) (ha : ‖a‖ < 1) :
    0 ≤ hole ν n I a :=
  integral_nonneg fun z => mul_nonneg (Nat.cast_nonneg _) (poissonP_pos ha z).le

theorem hole_factor (ν : Measure Circle) (n : ℕ) (hI : MeasurableSet I) (a : ℂ) :
    hole ν n I a = n * ∫ z, poissonP a z * out I z ∂ν := by
  have he (z) : poissonP a z * out I z = Iᶜ.indicator (poissonP a) z := by
    by_cases h : z ∈ Iᶜ
    · rw [out, Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
    rw [out, Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
  unfold hole nominal
  simp_rw [he, integral_const_mul, integral_indicator hI.compl]

private theorem outer_point (hν : ν.real univ = 2 * π) (hn : 0 < n) (ha : ‖a‖ < 1)
    (hγ : 0 ≤ γ) (hg : γ ≤ 1) (hd : 0 ≤ δ) (v : Profile ν u) (hu : (∫ z, u z ∂ν) = n)
    (h : ∀ᵐ z ∂ν, |circlePotential ν u z - circlePotential ν (nominal n a) z| ≤ δ)
    (hb : ∀ y : Fin n → Circle, ensembleAt n γ ha y ≤ B * prodLaw (poissonP a) y)
    (I : Set Circle) :
    ∀ᵐ y ∂configBase ν n, exp (-4 * n * δ) * ∑ i, exitTest I ha γ B u i y ≤
      (inside n I)ᶜ.indicator (weight ν γ u (extend I u (nominal n a))) y := by
  have hs := extend_nonneg I v (nominal_profile ν n ha)
  filter_upwards [reference_floor hν hn ha hγ hg hd v hu h hs] with y hy
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    exitTest_le hn ha v.nn I γ B i y (hb y)
  rw [← Finset.mul_sum] at ht
  have hr := ht.trans (mul_le_mul_of_nonneg_left (single_sum I v.nn (nominal_pos hn ha) y)
    (ensembleAt_nonneg _ _ _))
  refine (mul_le_mul_of_nonneg_left hr (exp_pos _).le).trans ?_
  by_cases he : y ∈ (inside n I)ᶜ
  · rw [Set.indicator_of_mem he, Set.indicator_of_mem he]
    exact hy
  rw [Set.indicator_of_notMem he, Set.indicator_of_notMem he, mul_zero, mul_zero]

theorem outside_lower (hν : ν.real univ = 2 * π) (hn : 0 < n) (ha : ‖a‖ < 1)
    (hγ : 0 ≤ γ) (hg : γ ≤ 1) (hd : 0 ≤ δ) (v : Profile ν u) (hu : (∫ z, u z ∂ν) = n)
    (h : ∀ᵐ z ∂ν, |circlePotential ν u z - circlePotential ν (nominal n a) z| ≤ δ)
    (hb : ∀ y : Fin n → Circle, ensembleAt n γ ha y ≤ B * prodLaw (poissonP a) y)
    (hI : MeasurableSet I) :
    exp (-4 * n * δ) * surviving n B (overlapMass ν n I a u) * hole ν n I a ≤
      ∫ y in (inside n I)ᶜ, weight ν γ u (extend I u (nominal n a)) y ∂configBase ν n := by
  have b := nominal_profile ν n ha
  have hw := weight_integrable n hγ hg v (extend_measurable hI v b)
    (extend_nonneg I v b) (extend_integrable hI v b)
  have ht := exitTest_integral hν hn ha hγ hI v B
  have h₁ := integrable_finsetSum Finset.univ fun i _ => (ht i).1
  have h₂ := hw.indicator (inside_measurable n hI).compl
  have he := integral_mono_ae (h₁.const_mul (exp (-4 * n * δ))) h₂
    (outer_point hν hn ha hγ hg hd v hu h hb I)
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => (ht i).1),
    Finset.sum_congr rfl (fun i _ => (ht i).2), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, integral_indicator (inside_measurable n hI).compl] at he
  refine le_trans ?_ he
  rw [hole_factor ν n hI]
  exact le_of_eq (by ring)

end Thermal.Stability.Rate.Leading.Fill
