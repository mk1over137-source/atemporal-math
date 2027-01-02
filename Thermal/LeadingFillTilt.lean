/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingFillPotential

@[expose] public section

/-!
# A lower bound on the tilt using the common part of two intensities
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Fill


variable {ν : Measure Circle} {n : ℕ} {γ : ℝ} {u R s : Circle → ℝ}

/-- The fraction retained in the common part. -/
def keep (s R : Circle → ℝ) (z : Circle) := min 1 (s z / R z)

theorem keep_range (hs : ∀ z, 0 ≤ s z) (hp : ∀ z, 0 < R z) (z : Circle) :
    keep s R z ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (div_nonneg (hs z) (hp z).le), min_le_left _ _⟩

theorem keep_measurable (hs : Measurable s) (hR : Measurable R) : Measurable (keep s R) :=
  measurable_const.min (hs.div hR)

private theorem fraction_le_power {x : ℝ} (hx : 0 ≤ x) (hγ : 0 ≤ γ) (hg : γ ≤ 1) :
    min 1 x ≤ x ^ (1 - γ) := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, min_eq_right zero_le_one]
    exact rpow_nonneg le_rfl _
  rcases le_total x 1 with ht | ht
  · rw [min_eq_right ht]
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge h ht (sub_le_self 1 hγ)
  rw [min_eq_left ht]
  exact one_le_rpow ht (sub_nonneg.mpr hg)

theorem tilt_floor (ν : Measure Circle) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (hs : ∀ z, 0 ≤ s z) (hp : ∀ z, 0 < R z) (y : Fin n → Circle) :
    weight ν γ R R y * (∏ i, keep s R (y i)) ≤ weight ν γ R s y := by
  have h (z) : R z ^ (1 - γ) * keep s R z ≤ s z ^ (1 - γ) := by
    have hr := fraction_le_power (div_nonneg (hs z) (hp z).le) hγ hg
    rw [Real.div_rpow (hs z) (hp z).le, le_div_iff₀ (rpow_pos_of_pos (hp z) _),
      mul_comm] at hr
    exact hr
  rw [weight_exponent, weight_exponent, mul_assoc, ← Finset.prod_mul_distrib]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
    (fun _ _ => mul_nonneg (rpow_nonneg (hp _).le _) (keep_range hs hp _).1) (fun _ _ => h _))
    (mul_nonneg (exp_pos _).le (rpow_nonneg (chordProduct_nonneg y) _))

variable [ν.IsHaarMeasure] {a : ℂ} {δ : ℝ}

theorem reference_floor (hν : ν.real univ = 2 * π) (hn : 0 < n) (ha : ‖a‖ < 1)
    (hγ : 0 ≤ γ) (hg : γ ≤ 1) (hd : 0 ≤ δ) (v : Profile ν u) (hu : (∫ z, u z ∂ν) = n)
    (h : ∀ᵐ z ∂ν, |circlePotential ν u z - circlePotential ν (nominal n a) z| ≤ δ)
    (hs : ∀ z, 0 ≤ s z) :
    ∀ᵐ y ∂configBase ν n, exp (-4 * n * δ) *
      (ensembleAt n γ ha y * ∏ i, keep s (nominal n a) (y i)) ≤ weight ν γ u s y := by
  have ht := potential_floor hγ hg hd v (nominal_profile ν n ha) hu (nominal_mass hν n ha) h hs
  filter_upwards [ht, reference_ae hν hn ha γ] with y hy he
  rw [← he]
  exact (mul_le_mul_of_nonneg_left (tilt_floor ν hγ hg hs (nominal_pos hn ha) y)
    (exp_pos _).le).trans hy

end Thermal.Stability.Rate.Leading.Fill
