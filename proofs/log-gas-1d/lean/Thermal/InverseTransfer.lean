/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
-/
import Thermal.Inverse

/-!
# Exact preservation of the thermal deficit from circle to line

The omitted point in the chart has zero measure. We compare both the
joint and the summed densities almost everywhere by pulling through
the Jacobian, then reuse the forward transfer theorem.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Cayley

private theorem agree {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {T : X → Y} {J : X → ℝ} {q r : Y → ℝ}
    (h : Jacobian μ ν T J) (hq : Measurable q) (hr : Measurable r)
    (he : ∀ x, J x * q (T x) = J x * r (T x)) : q =ᵐ[ν] r := by
  rw [← h.map]
  exact (ae_map_iff h.forward.aemeasurable (measurableSet_eq_fun hq hr)).mpr
    (ae_of_all _ fun x => mul_left_cancel₀ (h.positive x).ne' (he x))

variable {n : ℕ} {ρ : Circle → ℝ} {P : (Fin n → Circle) → ℝ}

theorem recover_density (hρ : Measurable ρ) : density (lineDensity ρ) =ᵐ[angle] ρ :=
  agree point_change (measurable_density (measurable_lineDensity hρ)) hρ
    (pull_density (lineDensity ρ))

theorem recover_joint (hP : Measurable P) :
    joint (lineJoint P) =ᵐ[Measure.pi (fun _ => angle)] P :=
  agree configuration_change (measurable_joint (measurable_lineJoint hP)) hP
    (pull_joint (lineJoint P))

private theorem recover_energy (hρ : Measurable ρ) :
    (∫ y, density (lineDensity ρ) y * circlePotential angle (density (lineDensity ρ)) y ∂angle) =
      ∫ y, ρ y * circlePotential angle ρ y ∂angle := by
  refine integral_congr_ae ?_
  filter_upwards [recover_density hρ] with y hy
  rw [hy, circlePotential, circlePotential]
  refine congrArg (ρ y * ·) (integral_congr_ae ?_)
  filter_upwards [recover_density hρ] with x hx
  rw [hx]

/-- Exact agreement of the gaps, with no continuity assumptions. -/
theorem inverse_transfer (hP : Measurable P) (hρ : Measurable ρ)
    (h : LineData (lineJoint P) (lineDensity ρ)) (γ : ℝ) :
    let μ := Measure.pi fun _ : Fin n => angle
    let μₙ := Measure.pi fun _ : Fin n => (volume : Measure ℝ)
    2 * γ * (∫ z, P z * pairSum z ∂μ) + (∫ z, P z * log (P z) ∂μ) -
      (γ * (∫ z, ρ z * circlePotential angle ρ z ∂angle) +
       (1 - γ) * (∫ z, ρ z * log (ρ z) ∂angle)) =
    2 * γ * (∫ x, lineJoint P x * pairSum x ∂μₙ) + (∫ x, lineJoint P x * log (lineJoint P x) ∂μₙ) -
      (γ * (∫ x, ∫ y, lineDensity ρ x * lineDensity ρ y * -log |x - y|) +
       (1 - γ) * (∫ x, lineDensity ρ x * log (lineDensity ρ x))) := by
  have hd := (h.transfer γ).2.2.2
  let μ := Measure.pi fun _ : Fin n => angle
  let Q := joint (lineJoint P)
  let r := density (lineDensity ρ)
  have hE : (∫ z, Q z * log (Q z) ∂μ) = ∫ z, P z * log (P z) ∂μ :=
    integral_congr_ae ((recover_joint hP).mono fun _ hx => congrArg (fun c => c * log c) hx)
  have hH : (∫ z, Q z * pairSum z ∂μ) = ∫ z, P z * pairSum z ∂μ :=
    integral_congr_ae ((recover_joint hP).mono fun z hx => congrArg (· * pairSum z) hx)
  have hS : (∫ z, r z * log (r z) ∂angle) = ∫ z, ρ z * log (ρ z) ∂angle :=
    integral_congr_ae ((recover_density hρ).mono fun _ hx => congrArg (fun c => c * log c) hx)
  rwa [recover_energy hρ, hE, hH, hS] at hd

end Thermal.Cayley
