/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTrialWeight

@[expose] public section

/-!
# A common subdensity controls the summed intensity
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} {n : ℕ} {ρ σ : Circle → ℝ}
  {B P W : (Fin n → Circle) → ℝ} {z h : ℝ}

/-- Projecting all labels of an unnormalized density multiplies its mass by n. -/
theorem projected_mass (hp : ∀ y, 0 ≤ B y) (hi : Integrable B (configBase ν n)) :
    (intensity ν B).real univ = n * ∫ y, B y ∂configBase ν n := by
  have ht := selected_mass (U := fun _ : Fin n => B) id (fun _ => hp) (fun _ => hi)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
  exact ht

/-- The same joint subdensity sits below both laws. Its projection can be
used for both intensities, without any exchangeability hypothesis. -/
theorem shared_mass_distance [IsFiniteMeasure ν] (d : Profile ν ρ) (e : Profile ν σ)
    (hr : (∫ z, ρ z ∂ν) = n) (hs : (∫ z, σ z ∂ν) = n)
    (hp : ∀ y, 0 ≤ B y) (hi : Integrable B (configBase ν n))
    (h₁ : intensity ν B ≤ law ν ρ) (h₂ : intensity ν B ≤ law ν σ) :
    (∫ z, |ρ z - σ z| ∂ν) ≤ 2 * n * (1 - ∫ y, B y ∂configBase ν n) := by
  obtain ⟨u, du, hu, hl⟩ := submeasure_profile d h₁
  have hk := (law_le_iff du.meas e.nn).mp (hu.trans_le h₂)
  have ht : ∀ᵐ z ∂ν, |ρ z - σ z| ≤ ρ z + σ z - 2 * u z := by
    filter_upwards [hk] with z hz
    exact abs_le.mpr ⟨by linarith only [hl z], by linarith only [hz]⟩
  have h₀ := projected_mass hp hi
  rw [← hu, law_mass du.nn du.mass] at h₀
  refine (integral_mono_ae (d.mass.sub' e.mass).abs
    ((d.mass.add e.mass).sub' (du.mass.const_mul 2)) ht).trans_eq ?_
  rw [integral_sub (d.mass.add e.mass) (du.mass.const_mul 2)]
  simp only [Pi.add_apply]
  rw [integral_add d.mass e.mass, integral_const_mul, hr, hs, h₀]
  ring

private theorem scaled_mass_shortfall (hz : 0 ≤ z) (hh : 0 ≤ h) {A : ℝ}
    (hA : 1 - h ≤ A) : 1 - (1 + z)⁻¹ * A ≤ h + z := by
  rw [sub_le_comm, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  nlinarith only [hA, mul_nonneg hz hh, sq_nonneg z]

/-- Normalizing a selected mass of 1+z loses at most z in addition to
the original shortfall h of the core. -/
theorem selected_distance [IsFiniteMeasure ν] (hn : 0 < n)
    (d : CircleData ν (fun y => (1 + z)⁻¹ * W y) ρ)
    (e : Profile ν σ) (hs : (∫ u, σ u ∂ν) = n)
    (hz : 0 ≤ z) (hh : 0 ≤ h) (hp : ∀ y, 0 ≤ B y)
    (hi : Integrable B (configBase ν n)) (hb : 1 - h ≤ ∫ y, B y ∂configBase ν n)
    (h₁ : B ≤ᵐ[configBase ν n] W) (h₂ : intensity ν B ≤ law ν σ) :
    (∫ u, |ρ u - σ u| ∂ν) ≤ 2 * n * (h + z) := by
  let D := fun y => (1 + z)⁻¹ * B y
  have hD (y) : 0 ≤ D y := mul_nonneg (by positivity) (hp y)
  have h₃ : intensity ν D ≤ law ν ρ := by
    refine (intensity_mono ?_).trans_eq d.hm
    exact h₁.mono fun _ h' => mul_le_mul_of_nonneg_left h' (by positivity)
  have h₄ : intensity ν D ≤ law ν σ := by
    refine (intensity_mono ?_).trans h₂
    exact ae_of_all _ fun y => mul_le_of_le_one_left (hp y)
      (inv_le_one_of_one_le₀ (le_add_of_nonneg_right hz))
  have h₅ := shared_mass_distance (profile_of_law hn d) e d.mass_eq hs hD
    (hi.const_mul _) h₃ h₄
  unfold D at h₅
  rw [integral_const_mul] at h₅
  exact h₅.trans (mul_le_mul_of_nonneg_left (scaled_mass_shortfall hz hh hb) (by positivity))

end Thermal.Stability.Rate.Leading
