/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCutLaw

@[expose] public section

/-!
# A single good cut for all dominated inside and outside laws

Measure restrictions will identify the groups. The measure of the
retained observations need only dominate half the conditional intensity.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Set

variable {ν : Measure Circle} {ρ u : Circle → ℝ} {p : ℝ}

theorem conditional_measure (dr : Profile ν ρ) (hp : p ≤ 1 / 2)
    (hu : ∀ᵐ z ∂ν, (1 - p) * u z ≤ ρ z) :
    law ν u ≤ (2 : ENNReal) • law ν ρ := by
  have h : law ν u ≤ law ν (fun z => 2 * ρ z) := by
    apply withDensity_mono
    filter_upwards [hu] with z hz
    apply ENNReal.ofReal_le_ofReal
    rcases le_total (u z) 0 with h | h
    · linarith only [h, dr.nn z]
    linarith only [hz, mul_le_mul_of_nonneg_right hp h]
  rw [law_scale ν dr.meas (by norm_num)] at h
  simpa using h

theorem axis_selection (dr : Profile ν ρ) (P : ℝ → Prop) (hp : ∀ᵐ t ∂cutBase, P t) :
    ∃ t : ℝ, 3 / 4 ≤ t ∧ t ≤ 5 / 4 ∧ P t ∧
    ∀ α β : Measure Circle, α ≤ (2 : ENNReal) • (law ν ρ).restrict (Metric.ball (1 : Circle) t) →
      β ≤ (2 : ENNReal) • (law ν ρ).restrict (Metric.ball (1 : Circle) t)ᶜ →
      (∫ z, crossLog z.1 z.2 ∂α.prod β) ≤ 128 * (∫ z, ρ z ∂ν) * axisMoment ν ρ := by
  let _ : IsFiniteMeasure (law ν ρ) :=
    isFiniteMeasure_withDensity_ofReal dr.mass.hasFiniteIntegral
  obtain ⟨t, ht, ht', h, hi, he⟩ := select_cut (law ν ρ) P hp
  refine ⟨t, ht, ht', h, fun _ _ ha hb => (crossAt_domination hi ha hb).trans ?_⟩
  rw [law_mass dr.nn dr.mass, integral_law ν dr.meas dr.nn] at he
  simp only [smul_eq_mul, mul_comm (ρ _)] at he
  unfold axisMoment
  linarith only [he]
end Thermal.Stability.Rate
