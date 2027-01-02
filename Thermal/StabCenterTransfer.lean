/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Assisted by OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.StabCenter
public import Thermal.StabCenterEnergy

@[expose] public section

/-!
# Centering finite free-energy data

The logarithms of the point and configuration Jacobians have the same
integral against the respective densities. The resulting corrections cancel
in the deficit for every exponent. The law is transported coordinatewise.
-/

open MeasureTheory Real Set

noncomputable section

namespace Thermal.Stability.CircleData

open Mobius

variable {n : ℕ} {ν : Measure Circle} {ρ : Circle → ℝ} {P : (Fin n → Circle) → ℝ}

theorem density_integrable (d : CircleData ν P ρ) (hn : 0 < n) : Integrable ρ ν :=
  Integrable.of_integral_ne_zero
    ((Poisson.intensity d.hρ d.h0 d.hp d.hm d.h1).trans_ne (Nat.cast_ne_zero.mpr hn.ne'))

variable [ν.IsHaarMeasure]

/-- Transport to any disk frame, with the same free-energy deficit. -/
theorem move (d : CircleData ν P ρ) (hn : 0 < n) (γ : ℝ) {a : ℂ} (ha : ‖a‖ < 1) :
    CircleData ν (movedJoint ha P) (movedDensity ha ρ) ∧
      deficit ν γ (movedJoint ha P) (movedDensity ha ρ) = deficit ν γ P ρ := by
  have hi := d.density_integrable hn
  have hA := log_K_integrable ha hi
  have hl : Measurable (fun x => log (K a x)) := measurable_log.comp (K_continuous ha).measurable
  have hc := d.hm.integrate d.hP d.hp d.hρ d.h0 hl hA
  simp only [← log_jac ha] at hc
  have hρ := measurable_movedDensity ha d.hρ
  have hP := measurable_movedJoint ha d.hP
  obtain ⟨hS, eS⟩ := (point_change ν ha).entropy hρ (pull_density ha ρ) d.hS hA
  obtain ⟨hJ, eJ⟩ := (configuration ν ha).entropy hP (pull_joint ha P) d.hE hc.1
  obtain ⟨hH, eH⟩ := moved_pairs ha d.hP d.hH hc.1
  obtain ⟨B, -, hb⟩ := Poisson.V_bounded hi d.h0 d.hS
  have hU : Integrable (fun x => ρ x * circlePotential ν ρ x) ν :=
    hi.mul_bdd (Poisson.measurable_circlePotential ν d.hρ).aestronglyMeasurable
      (ae_of_all _ fun x => (norm_eq_abs _).trans_le (hb x))
  have eD := moved_self ha d.hρ hi hU
  rw [Poisson.intensity d.hρ d.h0 d.hp d.hm d.h1] at eD
  rw [hc.2] at eH eJ
  refine ⟨⟨hρ, fun _ => div_nonneg (d.h0 _) (K_pos ha _).le, hP,
    fun _ => div_nonneg (d.hp _) (jac_pos ha _).le, moved_marginal ha d.hP d.hρ d.hm, ?_,
    hJ, hH, hS⟩, ?_⟩
  · rw [(configuration ν ha).integral hP]
    simpa only [pull_joint] using d.h1
  · have h := change_of_variables eH eD eS eJ γ
    unfold deficit
    dsimp only
    linarith only [h]

/-- Choose a disk frame in which the summed marginal has zero first moment. -/
theorem center (d : CircleData ν P ρ) (hn : 0 < n) (γ : ℝ) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    ∃ (a : ℂ) (ha : ‖a‖ < 1) (P' : (Fin n → Circle) → ℝ) (ρ' : Circle → ℝ),
      CircleData ν P' ρ' ∧ deficit ν γ P' ρ' = deficit ν γ P ρ ∧
      (μ.withDensity fun x => ENNReal.ofReal (P x)).map (shifts ha) =
        μ.withDensity (fun x => ENNReal.ofReal (P' x)) ∧ circleModes ν ρ' 0 = 0 := by
  let := Weighted.haar_nullSingleton ν
  obtain ⟨a, ha, he⟩ := exists_density_center (d.density_integrable hn) d.h0
  obtain ⟨h', hd⟩ := d.move hn γ ha
  refine ⟨a, ha, movedJoint ha P, movedDensity ha ρ, h', hd, moved_law ha d.hP ν, ?_⟩
  rw [← moved_moment ha ρ ν] at he
  simp only [Complex.real_smul] at he
  simp [circleModes, he]

end Thermal.Stability.CircleData

namespace Thermal.Cayley.LineData

/-- The finite line hypotheses transport to the circular class, with the
same deficit at the Dyson cost and the exact pushforward of the joint law. -/
theorem to_circle {n : ℕ} {P : (Fin n → ℝ) → ℝ} {ρ : ℝ → ℝ}
    (h : LineData P ρ) (γ : ℝ) :
    let μ := Measure.pi fun _ : Fin n => (volume : Measure ℝ)
    let μ' := Measure.pi fun _ : Fin n => angle
    Stability.CircleData angle (joint P) (density ρ) ∧
      Stability.deficit angle γ (joint P) (density ρ) =
        2 * γ * (∫ x, P x * pairSum x ∂μ) + (∫ x, P x * log (P x) ∂μ) -
          (γ * (∫ x, ∫ y, ρ x * ρ y * -log |x - y|) +
            (1 - γ) * (∫ x, ρ x * log (ρ x)) - dysonCost n γ) ∧
      (μ.withDensity fun x => ENNReal.ofReal (P x)).map points =
        μ'.withDensity (fun z => ENNReal.ofReal (joint P z)) := by
  obtain ⟨hE, hH, hS, he⟩ := h.transfer γ
  refine ⟨⟨measurable_density h.measurable, density_nonneg h.positive,
    measurable_joint h.law, joint_nonneg h.nonneg, Cayley.marginal h.law h.measurable h.marginal,
    h.joint_mass, hE, hH, hS⟩, ?_, configuration_change.density_map h.law
      (measurable_joint h.law) (pull_joint P)⟩
  unfold Stability.deficit
  dsimp only
  linarith only [he]

end Thermal.Cayley.LineData
