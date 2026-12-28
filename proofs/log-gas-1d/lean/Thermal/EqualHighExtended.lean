/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Assisted by OpenAI Codex.
-/
import Thermal.EqualHighModel
import Thermal.ExtendedIntegral
import Thermal.InverseAll

/-!
# Finite and extended equality

A positive multiple of either divergent term gives positive infinity.
On the line, pull the model back to verify the two finiteness conditions.
-/

open MeasureTheory Real Set

noncomputable section

namespace Thermal

namespace Extended

/-- A finite equality test extends when its proposed solutions have finite integrals. -/
theorem lift_equality {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    {c A : ℝ} {R : Prop} (hc : 0 < c) (hf : Measurable f) (hg : Measurable g)
    (hn : Integrable (fun x => max (-f x) 0) μ)
    (hm : Integrable (fun x => max (-g x) 0) μ)
    (hfin : Integrable g μ → Integrable f μ →
      (A = c * (∫ x, f x ∂μ) + ∫ x, g x ∂μ ↔ R))
    (hmod : R → Integrable g μ ∧ Integrable f μ) :
    (A : EReal) = (c : EReal) * integral μ f + integral μ g ↔ R := by
  by_cases h1 : Integrable f μ
  · rw [integral_eq h1, ← EReal.coe_mul]
    by_cases h2 : Integrable g μ
    · rw [integral_eq h2, ← EReal.coe_add]
      exact EReal.coe_injective.eq_iff.trans (hfin h2 h1)
    · rw [integral_top hg hm h2, EReal.coe_add_top]
      exact iff_of_false (EReal.coe_ne_top _) fun hr => h2 (hmod hr).1
  · have hr : ¬R := fun h => h1 (hmod h).2
    rw [integral_top hf hn h1, EReal.mul_top_of_pos (EReal.coe_pos.mpr hc)]
    by_cases h2 : Integrable g μ
    · rw [integral_eq h2, EReal.top_add_coe]
      exact iff_of_false (EReal.coe_ne_top _) hr
    · rw [integral_top hg hm h2, EReal.top_add_top]
      exact iff_of_false (EReal.coe_ne_top _) hr

end Extended

open Cayley

/-- Integrability on the line follows from the circle equality model. -/
theorem line_model_finite {n : ℕ} {γ : ℝ} (hγ : 0 < γ) (hg : γ ≤ 1) (hn : 0 < n)
    {ρ : ℝ → ℝ} {P : (Fin n → ℝ) → ℝ}
    (hP : Measurable P) (hp : ∀ x, 0 ≤ P x) (h1 : ∫ x, P x ∂Measure.pi (fun _ => volume) = 1)
    (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (hm : HasSummedMarginal (Measure.pi fun _ : Fin n => volume) volume P ρ)
    (hr : Profiles angle n γ (density ρ))
    (hW : let ν := Measure.pi fun _ : Fin n => angle
          let W := gibbsWeight γ (chordProduct (n := n)) (density ρ)
            (circlePotential angle (density ρ))
          joint P =ᵐ[ν] fun x => W x / ∫ y, W y ∂ν) :
    LineData P ρ := by
  have hJ : ∫ z, joint P z ∂Measure.pi (fun _ => angle) = 1 := by
    rw [configuration_change.integral (measurable_joint hP)]
    simpa only [pull_joint] using h1
  obtain ⟨hE, hH⟩ := circle_model_finite hγ hg hn (measurable_density hρ) (density_nonneg h0)
    (measurable_joint hP) (joint_nonneg hp) (marginal hP hρ hm) hJ hr hW
  have h := inverse_data hn (measurable_density hρ) (density_nonneg h0)
    (measurable_joint hP) (joint_nonneg hp) (marginal hP hρ hm) hJ hE hH
    (hr.integrable_entropy (measurable_density hρ) (density_nonneg h0))
  have hP' : lineJoint (joint P) = P := funext (pull_joint P)
  have hρ' : lineDensity (density ρ) = ρ := funext (pull_density ρ)
  rwa [hP', hρ'] at h

end Thermal
