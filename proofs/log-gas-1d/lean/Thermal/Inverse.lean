/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
-/
import Thermal.InverseMoment

/-!
# Joint density, marginals and inverse entropy under Cayley transport
-/

open MeasureTheory Real
open scoped ENNReal

noncomputable section

namespace Thermal.Cayley

theorem Jacobian.entropy_pull {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {T : X → Y} {J p : X → ℝ} {q : Y → ℝ}
    (h : Jacobian μ ν T J) (hq : Measurable q) (he : ∀ x, J x * q (T x) = p x)
    (hS : Integrable (fun y => q y * log (q y)) ν)
    (hA : Integrable (fun x => p x * log (J x)) μ) :
    Integrable (fun x => p x * log (p x)) μ := by
  have hi := (h.integrable (hq.mul (measurable_log.comp hq))).mp hS
  refine (hA.add hi).congr (ae_of_all _ fun x => ?_)
  dsimp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply]
  rw [← mul_assoc, he, ← mul_add]
  by_cases hz : q (T x) = 0
  · rw [← he, hz]
    ring
  rw [← he, log_mul (h.positive x).ne' hz]

variable {n : ℕ}

/-- The configuration density on the line obtained from a law on the circle. -/
def lineJoint (P : (Fin n → Circle) → ℝ) (x : Fin n → ℝ) : ℝ := det x * P (points x)

variable {ρ : Circle → ℝ} {P : (Fin n → Circle) → ℝ}

theorem measurable_lineJoint (hP : Measurable P) : Measurable (lineJoint P) :=
  measurable_det.mul (hP.comp measurable_points)

theorem lineJoint_nonneg (hp : ∀ x, 0 ≤ P x) (x : Fin n → ℝ) : 0 ≤ lineJoint P x :=
  mul_nonneg (det_pos x).le (hp _)

theorem inverse_marginal (hP : Measurable P) (hρ : Measurable ρ)
    (hm : HasSummedMarginal (Measure.pi fun _ : Fin n => angle) angle P ρ) :
    HasSummedMarginal (Measure.pi fun _ : Fin n => volume) volume (lineJoint P)
      (lineDensity ρ) := by
  unfold HasSummedMarginal at hm ⊢
  rw [← configuration_change.density_map (measurable_lineJoint hP) hP (fun _ => rfl),
    ← point_change.density_map (measurable_lineDensity hρ) hρ (fun _ => rfl)] at hm
  have h := congrArg (Measure.map back) hm
  rw [← Measure.sum_fintype, Measure.map_sum measurable_back.aemeasurable,
    Measure.map_map measurable_back measurable_point, show back ∘ point = id from funext back_point,
    Measure.map_id] at h
  rw [← Measure.sum_fintype, ← h]
  refine congrArg Measure.sum (funext fun i => ?_)
  rw [Measure.map_map (measurable_pi_apply i) measurable_points,
    Measure.map_map measurable_back ((measurable_pi_apply i).comp measurable_points)]
  simp only [Function.comp_def, points, back_point]

theorem inverse_pairs (hP : Measurable P)
    (hH : Integrable (fun z => P z * pairSum z) (Measure.pi fun _ => angle))
    (hA : Integrable (fun x => lineJoint P x * log (det x)) (Measure.pi fun _ => volume)) :
    Integrable (fun x => lineJoint P x * pairSum x) (Measure.pi fun _ => volume) := by
  have hm : Measurable (fun z => P z * pairSum z) := by
    refine hP.mul ?_
    unfold pairSum
    fun_prop
  have hh := (configuration_change.integrable hm).mp hH
  refine (hh.add (hA.const_mul ((n - 1 : ℝ) / 2))).congr ?_
  filter_upwards [distinct_ae volume] with x hx
  rw [Pi.add_apply, ← mul_assoc (det x)]
  change lineJoint P x * pairSum (points x) + _ = _
  linear_combination lineJoint P x / 2 * pairSum_points hx

private theorem positive_entropy {r : ℝ → ℝ} (h0 : ∀ x, 0 ≤ r x)
    (hi : Integrable (fun x => r x * log (r x))) :
    Integrable (fun x => r x * log⁺ (r x)) := by
  refine ((integrable_zero _ _ _).sup hi).congr (ae_of_all _ fun x => ?_)
  change max 0 (r x * log (r x)) = r x * max 0 (log (r x))
  rw [mul_max_of_nonneg _ _ (h0 x), mul_zero]

private theorem lineDensity_integrable (hρ : Measurable ρ) (h0 : ∀ z, 0 ≤ ρ z)
    (he : Integrable (fun y => ρ y * log (ρ y)) angle) :
    Integrable (lineDensity ρ) := by
  apply (point_change.integrable hρ).mp
  refine (he.abs.add (integrable_const (exp 1))).mono' hρ.aestronglyMeasurable ?_
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_of_nonneg (h0 x), Pi.add_apply]
  by_cases h : ρ x ≤ exp 1
  · exact h.trans (le_add_of_nonneg_left (abs_nonneg _))
  have hl := log_le_log (exp_pos 1) (le_of_not_ge h)
  rw [log_exp] at hl
  exact ((le_mul_of_one_le_right (h0 x) hl).trans (le_abs_self _)).trans
    (le_add_of_nonneg_right (exp_pos _).le)

/-- A finite angular density always produces admissible line data. -/
theorem inverse_data (hn : 0 < n) (hρ : Measurable ρ) (h0 : ∀ z, 0 ≤ ρ z)
    (hP : Measurable P) (hp : ∀ z, 0 ≤ P z)
    (hm : HasSummedMarginal (Measure.pi fun _ : Fin n => angle) angle P ρ)
    (h1 : ∫ x, P x ∂Measure.pi (fun _ : Fin n => angle) = 1)
    (hE : Integrable (fun z => P z * log (P z)) (Measure.pi fun _ => angle))
    (hH : Integrable (fun z => P z * pairSum z) (Measure.pi fun _ => angle))
    (hS : Integrable (fun y => ρ y * log (ρ y)) angle) :
    LineData (lineJoint P) (lineDensity ρ) := by
  have hm' := inverse_marginal hP hρ hm
  have hρ' := measurable_lineDensity hρ
  have h0' := lineDensity_nonneg h0
  have hM := lineMoment hρ h0 hS
  have hA := integrable_log_jac hρ' h0' (lineDensity_integrable hρ h0 hS) hM
  have hB := (hm'.integrate (measurable_lineJoint hP) (lineJoint_nonneg hp) hρ' h0'
    (measurable_log.comp measurable_jac) hA).1
  simp only [Function.comp_apply, ← log_det] at hB
  rw [configuration_change.integral hP] at h1
  exact ⟨hn, measurable_lineJoint hP, lineJoint_nonneg hp, h1, hρ', h0', hm', hM,
    positive_entropy h0' (point_change.entropy_pull hρ (fun _ => rfl) hS hA),
    configuration_change.entropy_pull hP (fun _ => rfl) hE hB, inverse_pairs hP hH hB⟩

end Thermal.Cayley
