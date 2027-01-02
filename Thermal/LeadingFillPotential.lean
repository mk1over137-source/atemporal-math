/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingFillReference

@[expose] public section

/-!
# Comparing the potential factor with the reference weight

The same additive error controls every coordinate. Symmetry of the
pairing gives the scalar estimate without bounding either potential
separately by a constant uniform in the pole.
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Fill


variable {ν : Measure Circle} [ν.IsHaarMeasure] {n : ℕ} {u R s : Circle → ℝ}
  {γ δ : ℝ}

private theorem pairing_upper (a : Profile ν u) (b : Profile ν R)
    (hu : (∫ z, u z ∂ν) = n) (hr : (∫ z, R z ∂ν) = n)
    (h : ∀ᵐ z ∂ν, |circlePotential ν u z - circlePotential ν R z| ≤ δ) :
    pairing ν u u - pairing ν R R ≤ 2 * n * δ := by
  have h₁ := (abs_le.mp (pairing_change a b a h)).2
  have h₂ := (abs_le.mp (pairing_change a b b h)).2
  rw [hu] at h₁
  rw [hr, pairing_comm b a] at h₂
  linarith only [h₁, h₂]

/-- The exponential scalar after combining all factors involving the potential. -/
def exponent (ν : Measure Circle) (γ : ℝ) (u : Circle → ℝ) (y : Fin n → Circle) :=
  -dysonCost n γ - γ * pairing ν u u + 2 * γ * ∑ i, circlePotential ν u (y i)

omit [ν.IsHaarMeasure] in
theorem weight_exponent (ν : Measure Circle) (γ : ℝ) (u s : Circle → ℝ)
    (y : Fin n → Circle) :
    weight ν γ u s y = exp (exponent ν γ u y) * chordProduct y ^ (2 * γ) *
      ∏ i, s (y i) ^ (1 - γ) := by
  rw [weight, exponent, Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum, Real.exp_add]
  ring

private theorem exponent_lower (hγ : 0 ≤ γ) (hg : γ ≤ 1) (hd : 0 ≤ δ)
    (a : Profile ν u) (b : Profile ν R) (hu : (∫ z, u z ∂ν) = n) (hr : (∫ z, R z ∂ν) = n)
    (h : ∀ᵐ z ∂ν, |circlePotential ν u z - circlePotential ν R z| ≤ δ) :
    ∀ᵐ y ∂configBase ν n, -4 * n * δ + exponent ν γ R y ≤ exponent ν γ u y := by
  have hm : ∀ᵐ y ∂configBase ν n,
      ∀ i, |circlePotential ν u (y i) - circlePotential ν R (y i)| ≤ δ :=
    ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => ν) i).ae h
  filter_upwards [hm] with y hy
  have hp := pairing_upper a b hu hr h
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => (abs_le.mp (hy i)).1
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hs
  unfold exponent
  linarith only [mul_le_mul_of_nonneg_left hp hγ, mul_le_mul_of_nonneg_left hs hγ,
    mul_le_mul_of_nonneg_right hg (mul_nonneg (Nat.cast_nonneg n) hd)]

theorem potential_floor (hγ : 0 ≤ γ) (hg : γ ≤ 1) (hd : 0 ≤ δ)
    (a : Profile ν u) (b : Profile ν R) (hu : (∫ z, u z ∂ν) = n) (hr : (∫ z, R z ∂ν) = n)
    (h : ∀ᵐ z ∂ν, |circlePotential ν u z - circlePotential ν R z| ≤ δ)
    (hs : ∀ z, 0 ≤ s z) :
    ∀ᵐ y ∂configBase ν n, exp (-4 * n * δ) * weight ν γ R s y ≤ weight ν γ u s y := by
  filter_upwards [exponent_lower hγ hg hd a b hu hr h] with y hy
  rw [weight_exponent, weight_exponent, ← mul_assoc, ← mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hy)
    (rpow_nonneg (chordProduct_nonneg y) _))
    (Finset.prod_nonneg fun _ _ => rpow_nonneg (hs _) _)

end Thermal.Stability.Rate.Leading.Fill
