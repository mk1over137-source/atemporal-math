/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingFillOuter

@[expose] public section

/-!
# Entropy controls the common mass with a moving reference pole
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Fill


variable {ν : Measure Circle} [ν.IsHaarMeasure] {n : ℕ} {I : Set Circle}
  {u : Circle → ℝ} {a : ℂ}

omit [ν.IsHaarMeasure] in
private theorem stay_error (hn : 0 < n) (ha : ‖a‖ < 1) (hI : MeasurableSet I)
    (hs : ∀ᵐ z ∂ν.restrict Iᶜ, u z = 0) :
    ∀ᵐ z ∂ν, |n * (poissonP a z * stay I u (nominal n a) z) - nominal n a z| ≤
      |u z - nominal n a z| := by
  filter_upwards [(ae_restrict_iff' hI.compl).mp hs] with z hz
  rw [← mul_assoc, ← show nominal n a z = n * poissonP a z from rfl, stay]
  by_cases h : z ∈ I
  · rw [Set.indicator_of_mem h, keep]
    have hp := nominal_pos hn ha z
    rcases le_total (u z) (nominal n a z) with hu | hu
    · rw [min_eq_right ((div_le_one hp).mpr hu), mul_div_cancel₀ _ hp.ne']
    rw [min_eq_left ((one_le_div hp).mpr hu), mul_one, sub_self, abs_zero]
    exact abs_nonneg _
  rw [Set.indicator_of_notMem h, mul_zero, hz h]

theorem overlap_error (hν : ν.real univ = 2 * π) (hn : 0 < n) (ha : ‖a‖ < 1)
    (hI : MeasurableSet I) (v : Profile ν u) (hu : (∫ z, u z ∂ν) = n)
    (hs : ∀ᵐ z ∂ν.restrict Iᶜ, u z = 0) :
    |n * overlapMass ν n I a u - (n : ℝ)| ≤
      √(4 * n * relative ν u (nominal n a)) := by
  have hq := (nominal_profile ν n ha).mass
  have hp := (stay_integrable ν hn ha hI v.meas v.nn).const_mul (n : ℝ)
  refine le_trans ?_ (Real.le_sqrt_of_sq_le (fit_pinsker hν hn ha v hu))
  conv_lhs =>
    rhs
    rhs
    rw [← nominal_mass hν n ha]
  rw [overlapMass, ← integral_const_mul, ← integral_sub hp hq, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (v.mass.sub' hq).abs
    ((stay_error hn ha hI hs).mono fun _ h => (Real.norm_eq_abs _).trans_le h)

variable {a : ℕ → ℂ} {u : ℕ → Circle → ℝ} {P : ℕ → (Fin n → Circle) → ℝ}

theorem overlap_limit (hν : ν.real univ = 2 * π) (hn : 0 < n) (hI : MeasurableSet I)
    (ha : ∀ᶠ j in atTop, ‖a j‖ < 1) (hd : ∀ᶠ j in atTop, CircleData ν (P j) (u j))
    (hs : ∀ᶠ j in atTop, ∀ᵐ z ∂ν.restrict Iᶜ, u j z = 0)
    (hr : Tendsto (fun j => relative ν (u j) (nominal n (a j))) atTop (𝓝 0)) :
    Tendsto (fun j => overlapMass ν n I (a j) (u j)) atTop (𝓝 1) := by
  have ht := (hr.const_mul (4 * (n : ℝ))).sqrt
  rw [mul_zero, sqrt_zero] at ht
  have he : Tendsto (fun j => n * overlapMass ν n I (a j) (u j)) atTop (𝓝 (n : ℝ)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ ht
    filter_upwards [ha, hd, hs] with j hj hj' hj''
    rw [Real.dist_eq]
    exact overlap_error hν hn hj hI (profile_of_law hn hj') hj'.mass_eq hj''
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  simpa only [div_self hn', mul_div_cancel_left₀ _ hn'] using he.div_const (n : ℝ)

end Thermal.Stability.Rate.Leading.Fill
