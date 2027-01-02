/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.Cayley

@[expose] public section

/-!
# Density and entropy under the Cayley change of variables

The same formulas apply to a single point and to the configuration. All
integrability claims are for ordinary real integrals.
-/

open MeasureTheory Real
open scoped ENNReal

noncomputable section

namespace Thermal.Cayley

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {T : X → Y} {J p : X → ℝ} {q : Y → ℝ}

/-- Change of the underlying measure, before inserting the probability density. -/
structure Jacobian (μ : Measure X) (ν : Measure Y) (T : X → Y) (J : X → ℝ) : Prop where
  forward : Measurable T
  measurable : Measurable J
  positive : ∀ x, 0 < J x
  map : (μ.withDensity fun x => ENNReal.ofReal (J x)).map T = ν

namespace Jacobian

variable (h : Jacobian μ ν T J)
include h

theorem integral {g : Y → ℝ} (hg : Measurable g) :
    ∫ z, g z ∂ν = ∫ x, J x * g (T x) ∂μ := by
  rw [← h.map, integral_map h.forward.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul h.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h.positive _).le, smul_eq_mul]

theorem integrable {g : Y → ℝ} (hg : Measurable g) :
    Integrable g ν ↔ Integrable (fun x => J x * g (T x)) μ := by
  rw [← h.map, integrable_map_measure hg.aestronglyMeasurable h.forward.aemeasurable,
    integrable_withDensity_iff_integrable_smul' h.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h.positive _).le, smul_eq_mul, Function.comp_def]

theorem density_map (hp : Measurable p) (hq : Measurable q) (he : ∀ x, J x * q (T x) = p x) :
    (μ.withDensity fun x => ENNReal.ofReal (p x)).map T =
      ν.withDensity fun y => ENNReal.ofReal (q y) := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have hm : Measurable (fun x => g (T x)) := hg.comp h.forward
  have hm' : Measurable (fun y => ENNReal.ofReal (q y) * g y) := hq.ennreal_ofReal.mul hg
  have hm'' : Measurable (fun x => ENNReal.ofReal (q (T x)) * g (T x)) := hm'.comp h.forward
  rw [lintegral_map hg h.forward, lintegral_withDensity_eq_lintegral_mul _ hp.ennreal_ofReal hm,
    lintegral_withDensity_eq_lintegral_mul _ hq.ennreal_ofReal hg, ← h.map]
  simp only [Pi.mul_apply]
  rw [lintegral_map hm' h.forward,
    lintegral_withDensity_eq_lintegral_mul _ h.measurable.ennreal_ofReal hm'']
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (h.positive x).le, he]

theorem entropy (hq : Measurable q) (he : ∀ x, J x * q (T x) = p x)
    (hS : Integrable (fun x => p x * log (p x)) μ)
    (hA : Integrable (fun x => p x * log (J x)) μ) :
    Integrable (fun y => q y * log (q y)) ν ∧
      (∫ y, q y * log (q y) ∂ν) = (∫ x, p x * log (p x) ∂μ) - ∫ x, p x * log (J x) ∂μ := by
  have hm : Measurable (fun y => q y * log (q y)) := hq.mul (measurable_log.comp hq)
  have hd (x : X) : J x * (q (T x) * log (q (T x))) = p x * log (p x) - p x * log (J x) := by
    rw [← mul_assoc, he, ← mul_sub]
    by_cases h0 : q (T x) = 0
    · rw [← he, h0]
      ring
    rw [← he, log_mul (h.positive x).ne' h0, add_sub_cancel_left]
  rw [h.integrable hm, h.integral hm, ← integral_sub hS hA]
  simp only [hd, and_true]
  exact hS.sub hA

end Jacobian

variable {n : ℕ}

/-- Density against ordinary angle measure. -/
def density (ρ : ℝ → ℝ) (z : Circle) : ℝ := ρ (back z) / jac (back z)

/-- Configuration density against product angle measure. -/
def joint (P : (Fin n → ℝ) → ℝ) (z : Fin n → Circle) : ℝ :=
  P (coords z) / det (coords z)

theorem point_change : Jacobian volume angle point jac :=
  ⟨measurable_point, measurable_jac, jac_pos, angle_map⟩

theorem configuration_change :
    Jacobian (Measure.pi fun _ : Fin n => (volume : Measure ℝ))
      (Measure.pi fun _ : Fin n => angle) points det :=
  ⟨measurable_points, measurable_det, det_pos, angle_pi⟩

variable {ρ : ℝ → ℝ} {P : (Fin n → ℝ) → ℝ}

theorem measurable_density (hρ : Measurable ρ) : Measurable (density ρ) :=
  (hρ.comp measurable_back).div (measurable_jac.comp measurable_back)

theorem measurable_joint (hP : Measurable P) : Measurable (joint P) :=
  (hP.comp measurable_coords).div (measurable_det.comp measurable_coords)

theorem density_nonneg (hρ : ∀ x, 0 ≤ ρ x) (z : Circle) : 0 ≤ density ρ z :=
  div_nonneg (hρ _) (jac_pos _).le

theorem joint_nonneg (hP : ∀ x, 0 ≤ P x) (z : Fin n → Circle) : 0 ≤ joint P z :=
  div_nonneg (hP _) (det_pos _).le

theorem pull_density (ρ : ℝ → ℝ) (x : ℝ) : jac x * density ρ (point x) = ρ x := by
  rw [density, back_point, mul_div_cancel₀ _ (jac_pos x).ne']

theorem pull_joint (P : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    det x * joint P (points x) = P x := by
  rw [joint, coords_points, mul_div_cancel₀ _ (det_pos x).ne']

theorem marginal (hP : Measurable P) (hρ : Measurable ρ)
    (hm : HasSummedMarginal (Measure.pi fun _ : Fin n => volume) volume P ρ) :
    HasSummedMarginal (Measure.pi fun _ : Fin n => angle) angle (joint P) (density ρ) := by
  unfold HasSummedMarginal at hm ⊢
  rw [← configuration_change.density_map hP (measurable_joint hP) (pull_joint P),
    ← point_change.density_map hρ (measurable_density hρ) (pull_density ρ), ← hm,
    ← Measure.sum_fintype, ← Measure.sum_fintype, Measure.map_sum measurable_point.aemeasurable]
  refine congrArg Measure.sum (funext fun i => ?_)
  rw [Measure.map_map (measurable_pi_apply i) measurable_points,
    Measure.map_map measurable_point (measurable_pi_apply i)]
  rfl

end Thermal.Cayley
