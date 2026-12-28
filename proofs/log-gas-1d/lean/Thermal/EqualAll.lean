/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Assisted by OpenAI Codex.
-/
import Thermal.EqualHighClip
import Thermal.EqualHighExtended
import Thermal.EqualShapes
import Thermal.FullCircle
import Thermal.FullLine

/-!
# Equality in the extended free-energy inequalities

The criteria cover all inverse temperatures and particle counts, including
one particle above the transition. On the line, use the Cayley coordinate
to describe both the marginal and the law. No joint integrability condition
or symmetry hypothesis is imposed.
-/

open MeasureTheory Real Set

noncomputable section

namespace Thermal
open Cayley

private theorem circle_finite_eq_iff (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    {n : ℕ} {γ : ℝ} (hγ : 0 < γ) (hn : 0 < n)
    {ρ : Circle → ℝ} {P : (Fin n → Circle) → ℝ}
    (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (hP : Measurable P) (hp : ∀ x, 0 ≤ P x)
    (hm : HasSummedMarginal (Measure.pi fun _ : Fin n => ν) ν P ρ)
    (h1 : ∫ x, P x ∂Measure.pi (fun _ : Fin n => ν) = 1)
    (hE : Integrable (fun x => P x * log (P x)) (Measure.pi fun _ : Fin n => ν))
    (hH : Integrable (fun x => P x * pairSum x) (Measure.pi fun _ : Fin n => ν))
    (hS : Integrable (fun y => ρ y * log (ρ y)) ν) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    let r := min γ 1
    let W := gibbsWeight r (chordProduct (n := n)) ρ (circlePotential ν ρ)
    γ * (∫ y, ρ y * circlePotential ν ρ y ∂ν) + (1 - γ) * (∫ y, ρ y * log (ρ y) ∂ν) -
      cost n γ = 2 * γ * (∫ x, P x * pairSum x ∂μ) + ∫ x, P x * log (P x) ∂μ ↔
      (γ ≤ 1 ∨ n = 1) ∧ Profiles ν n r ρ ∧
      P =ᵐ[μ] fun x => W x / ∫ y, W y ∂μ := by
  have h := circle_shapes ν hν (lt_min hγ one_pos) (min_le_right _ _) hn
    hρ h0 hP hp hm h1 hE hH hS
  exact (circle_clip_eq_iff (γ := γ) ν hν hn hρ h0 hP hp hm h1 hE hH hS).trans
    (and_congr_right' h)

private theorem line_finite_eq_iff {n : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {ρ : ℝ → ℝ} {P : (Fin n → ℝ) → ℝ} (h : LineData P ρ) :
    let μ := Measure.pi fun _ : Fin n => (volume : Measure ℝ)
    let ν := Measure.pi fun _ : Fin n => angle
    let r := min γ 1
    let W := gibbsWeight r (chordProduct (n := n)) (density ρ)
      (circlePotential angle (density ρ))
    γ * (∫ x, ∫ y, ρ x * ρ y * -log |x - y|) + (1 - γ) * (∫ x, ρ x * log (ρ x)) -
      cost n γ = 2 * γ * (∫ x, P x * pairSum x ∂μ) + ∫ x, P x * log (P x) ∂μ ↔
      (γ ≤ 1 ∨ n = 1) ∧ Profiles angle n r (density ρ) ∧
      joint P =ᵐ[ν] fun x => W x / ∫ y, W y ∂ν := by
  have hν : angle.real univ = 2 * π := by
    rw [Measure.real, angle_mass, ENNReal.toReal_ofReal two_pi_pos.le]
  obtain ⟨hJ, hH, hS, ht⟩ := h.transfer γ
  have he := circle_finite_eq_iff angle hν hγ h.size
    (measurable_density h.measurable) (density_nonneg h.positive)
    (measurable_joint h.law) (joint_nonneg h.nonneg)
    (marginal h.law h.measurable h.marginal) h.joint_mass hJ hH hS
  refine Iff.trans ?_ he
  constructor <;> intro h' <;> linarith only [ht, h']

/-- Equality for the circle, with the hypotheses of `circle_free_energy`. -/
theorem circle_free_energy_eq_iff (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    {n : ℕ} {β : ℝ} (hβ : 0 < β) (hn : 0 < n)
    {ρ : Circle → ℝ} {P : (Fin n → Circle) → ℝ}
    (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (hP : Measurable P) (hp : ∀ x, 0 ≤ P x)
    (hm : HasSummedMarginal (Measure.pi fun _ : Fin n => ν) ν P ρ)
    (h1 : ∫ x, P x ∂Measure.pi (fun _ : Fin n => ν) = 1)
    (hent : Integrable (fun x => ρ x * log⁺ (ρ x)) ν) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    let γ := β / 2
    let r := min γ 1
    let W := gibbsWeight r (chordProduct (n := n)) ρ (circlePotential ν ρ)
    (((β / 2) * (∫ y, ρ y * circlePotential ν ρ y ∂ν) +
      (1 - β / 2) * (∫ y, ρ y * log (ρ y) ∂ν) - Cayley.cost n (β / 2) : ℝ) : EReal) =
      (β : EReal) * Extended.integral μ (fun x => P x * pairSum x) +
        Extended.integral μ (fun x => P x * log (P x)) ↔
      (γ ≤ 1 ∨ n = 1) ∧ Profiles ν n r ρ ∧
      P =ᵐ[μ] fun x => W x / ∫ y, W y ∂μ := by
  have hg := half_pos hβ
  obtain ⟨hJ, hH⟩ := Extended.circle_negative ν hP hp h1
  refine Extended.lift_equality hβ (hP.mul (by unfold pairSum; fun_prop))
    (hP.mul (measurable_log.comp hP)) hH hJ ?_ ?_
  · intro hE hI
    simpa only [show 2 * (β / 2) = β by ring] using circle_finite_eq_iff ν hν hg hn
      hρ h0 hP hp hm h1 hE hI (entropy_of_posLog hρ h0 hent)
  · rintro ⟨-, hr, hw⟩
    exact circle_model_finite (lt_min hg one_pos) (min_le_right _ _) hn
      hρ h0 hP hp hm h1 hr hw

/-- Equality for the line, with the hypotheses of `line_free_energy`. -/
theorem line_free_energy_eq_iff {n : ℕ} {β : ℝ} (hβ : 0 < β) (hn : 0 < n)
    {ρ : ℝ → ℝ} {P : (Fin n → ℝ) → ℝ}
    (hP : Measurable P) (hp : ∀ x, 0 ≤ P x) (h1 : ∫ x, P x ∂Measure.pi (fun _ => volume) = 1)
    (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (hm : HasSummedMarginal (Measure.pi fun _ : Fin n => volume) volume P ρ)
    (hmom : Integrable fun x => ρ x * log (1 + |x|))
    (hent : Integrable fun x => ρ x * log⁺ (ρ x)) :
    let μ := Measure.pi fun _ : Fin n => (volume : Measure ℝ)
    let γ := β / 2
    let ν := Measure.pi fun _ : Fin n => angle
    let r := min γ 1
    let W := gibbsWeight r (chordProduct (n := n)) (density ρ)
      (circlePotential angle (density ρ))
    (((β / 2) * (∫ x, ∫ y, ρ x * ρ y * -log |x - y|) +
      (1 - β / 2) * (∫ x, ρ x * log (ρ x)) - Cayley.cost n (β / 2) : ℝ) : EReal) =
      (β : EReal) * Extended.integral μ (fun x => P x * pairSum x) +
        Extended.integral μ (fun x => P x * log (P x)) ↔
      (γ ≤ 1 ∨ n = 1) ∧ Profiles angle n r (density ρ) ∧
      joint P =ᵐ[ν] fun x => W x / ∫ y, W y ∂ν := by
  have hg := half_pos hβ
  obtain ⟨hJ, hH⟩ := Extended.line_negative hP hp h1 hρ h0 hm hmom
  refine Extended.lift_equality hβ (hP.mul (by unfold pairSum; fun_prop))
    (hP.mul (measurable_log.comp hP)) hH hJ ?_ ?_
  · intro hE hI
    have h : LineData P ρ := ⟨hn, hP, hp, h1, hρ, h0, hm, hmom, hent, hE, hI⟩
    simpa only [show 2 * (β / 2) = β by ring] using line_finite_eq_iff hg h
  · rintro ⟨-, hr, hw⟩
    have h := line_model_finite (lt_min hg one_pos) (min_le_right _ _) hn
      hP hp h1 hρ h0 hm hr hw
    exact ⟨h.finiteJ, h.finiteH⟩

end Thermal
