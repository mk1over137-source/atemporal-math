/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Assisted by OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.StabCenterData
public import Thermal.StabCompactKernel

@[expose] public section

/-!
# Two interaction corrections in the new circular frame

Each endpoint of a chord supplies half its log Jacobian. In the joint
interaction it meets `n - 1` other coordinates. In the self-interaction it
meets the full mass `n` of the summed marginal.
-/

open MeasureTheory Real Set

noncomputable section

namespace Thermal.Mobius

variable {a : ℂ} {n : ℕ} {ν : Measure Circle} [ν.IsHaarMeasure]
  {ρ : Circle → ℝ} {P : (Fin n → Circle) → ℝ}

/-- The collision diagonals have zero product measure. The correction outside
them preserves absolute integrability of the joint interaction. -/
theorem moved_pairs (ha : ‖a‖ < 1) (hP : Measurable P)
    (hH : Integrable (fun x => P x * pairSum x) (Measure.pi fun _ => ν))
    (hA : Integrable (fun x => P x * log (jac a x)) (Measure.pi fun _ => ν)) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    Integrable (fun z => movedJoint ha P z * pairSum z) μ ∧
      2 * (∫ z, movedJoint ha P z * pairSum z ∂μ) =
        2 * (∫ x, P x * pairSum x ∂μ) - (n - 1 : ℝ) * (∫ x, P x * log (jac a x) ∂μ) := by
  let := Weighted.haar_nullSingleton ν
  have hm : Measurable (fun z => movedJoint ha P z * pairSum z) := by
    refine (measurable_movedJoint ha hP).mul ?_
    unfold pairSum
    fun_prop
  dsimp only
  rw [(configuration ν ha).integrable hm, (configuration ν ha).integral hm]
  have hh : (fun x => jac a x * (movedJoint ha P (shifts ha x) * pairSum (shifts ha x))) =ᵐ[
      Measure.pi fun _ => ν] fun x => P x * pairSum x - ((n - 1 : ℝ) / 2) * (P x * log (jac a x)) := by
    filter_upwards [distinct_ae ν] with x hx
    rw [← mul_assoc, pull_joint]
    linear_combination P x / 2 * pair_change ha hx
  have hc := hA.const_mul ((n - 1 : ℝ) / 2)
  refine ⟨(hH.sub hc).congr hh.symm, ?_⟩
  rw [integral_congr_ae hh, integral_sub hH hc, integral_const_mul]
  ring

omit [ν.IsHaarMeasure] in
theorem log_K_integrable (ha : ‖a‖ < 1) (hi : Integrable ρ ν) :
    Integrable (fun x => ρ x * log (K a x)) ν := by
  have hl := (K_continuous ha).log (fun x => (K_pos ha x).ne')
  obtain ⟨B, hb⟩ := isCompact_univ.exists_bound_of_continuousOn hl.continuousOn
  exact hi.mul_bdd hl.aestronglyMeasurable (ae_of_all _ fun x => hb x (mem_univ x))

private theorem moved_potential (ha : ‖a‖ < 1) (hρ : Measurable ρ) (hi : Integrable ρ ν) :
    ∀ᵐ x ∂ν, circlePotential ν (movedDensity ha ρ) (shift ha x) =
      circlePotential ν ρ x - (log (K a x) * (∫ y, ρ y ∂ν) + (∫ y, ρ y * log (K a y) ∂ν)) / 2 := by
  let := Weighted.haar_nullSingleton ν
  have hA := log_K_integrable ha hi
  filter_upwards [(Stability.Cutoff.potential_mean hρ hi).2.2] with x hx
  have hm : Measurable (fun z => movedDensity ha ρ z * -log (dist (shift ha x) z)) :=
    (measurable_movedDensity ha hρ).mul (by fun_prop)
  have hc : Integrable (fun y => (log (K a x) * ρ y + ρ y * log (K a y)) / 2) ν :=
    ((hi.const_mul _).add hA).div_const 2
  rw [circlePotential, (point_change ν ha).integral hm, circlePotential,
    ← integral_const_mul, ← integral_add (hi.const_mul _) hA, ← integral_div,
    ← integral_sub hx hc]
  refine integral_congr_ae ?_
  filter_upwards [ν.ae_ne x] with y hy
  rw [← mul_assoc, pull_density, log_chord ha hy.symm]
  ring

/-- The full mean-field correction, including both endpoints of each chord. -/
theorem moved_self (ha : ‖a‖ < 1) (hρ : Measurable ρ) (hi : Integrable ρ ν)
    (hU : Integrable (fun x => ρ x * circlePotential ν ρ x) ν) :
    (∫ z, movedDensity ha ρ z * circlePotential ν (movedDensity ha ρ) z ∂ν) =
      (∫ x, ρ x * circlePotential ν ρ x ∂ν) - (∫ x, ρ x ∂ν) * (∫ x, ρ x * log (K a x) ∂ν) := by
  have hm := measurable_movedDensity ha hρ
  have hA := log_K_integrable ha hi
  have hu : Measurable (fun z => movedDensity ha ρ z * circlePotential ν (movedDensity ha ρ) z) :=
    hm.mul (Poisson.measurable_circlePotential ν hm)
  rw [(point_change ν ha).integral hu]
  let m := ∫ x, ρ x ∂ν
  let A := ∫ x, ρ x * log (K a x) ∂ν
  calc
    _ = ∫ x, ρ x * circlePotential ν ρ x - (ρ x * log (K a x) * m + ρ x * A) / 2 ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [moved_potential ha hρ hi] with x hx
      rw [← mul_assoc, pull_density, hx]
      dsimp [m, A]
      ring
    _ = _ := by
      have hc : Integrable (fun x => (ρ x * log (K a x) * m + ρ x * A) / 2) ν :=
        ((hA.mul_const m).add (hi.mul_const A)).div_const 2
      rw [integral_sub hU hc,
        integral_div, integral_add (hA.mul_const m) (hi.mul_const A), integral_mul_const,
        integral_mul_const]
      dsimp [m, A]
      ring

end Thermal.Mobius
