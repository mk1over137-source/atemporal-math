/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.EqualDiskMoments
public import Mathlib.Analysis.Complex.Poisson

@[expose] public section

/-!
# Moments of the Poisson density on the circle
-/

open MeasureTheory Real Set Filter Topology
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Mobius

open Cayley

variable {a : ℂ}

theorem numerator (ha : ‖a‖ < 1) : 0 < 1 - ‖a‖ ^ 2 :=
  sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr (by rwa [abs_norm]))

theorem denominator (ha : ‖a‖ < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) : 1 - a * z ≠ 0 := by
  refine sub_ne_zero.mpr fun he => ?_
  have h : ‖a * z‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg a) hz).trans_lt ha
  rw [← he, norm_one] at h
  exact h.false

theorem K_pos (ha : ‖a‖ < 1) (z : Circle) : 0 < K a z :=
  div_pos (numerator ha) (pow_pos (norm_pos_iff.mpr (denominator ha (Circle.norm_coe z).le)) _)

theorem K_continuous (ha : ‖a‖ < 1) : Continuous (K a) := by
  unfold K
  have hc : Continuous (fun z : Circle => ‖1 - a * (z : ℂ)‖^2) := by fun_prop
  refine Continuous.div continuous_const hc (fun z => ?_)
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (denominator ha (Circle.norm_coe z).le))

theorem norm_numerator (a : ℂ) (z : Circle) :
    ‖(z : ℂ) - conj a‖ = ‖1 - a * (z : ℂ)‖ := by
  have he : conj ((z : ℂ) - conj a) * (z : ℂ) = 1 - a * (z : ℂ) := by
    rw [map_sub, starRingEnd_self_apply, sub_mul, Complex.conj_mul', Circle.norm_coe]
    simp
  rw [← he, norm_mul, Complex.norm_conj, Circle.norm_coe, mul_one]

theorem K_eq (a : ℂ) (z : Circle) : K a z = poissonKernel 0 (conj a) z := by
  rw [K, poissonKernel_def, sub_zero, sub_zero, norm_numerator, Complex.norm_conj, Circle.norm_coe,
    one_pow]

private theorem angle_formula (ha : ‖a‖ < 1) {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (Metric.ball 0 1)) :
    (∫ z, K a z • f z ∂angle) = (2 * π : ℝ) • f (conj a) := by
  have hw : conj a ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball] using ha
  have hi : Continuous (fun z : Circle => K a z • f z) := by
    apply (K_continuous ha).smul
    refine hf.continuousOn.comp_continuous continuous_subtypeVal (fun z => ?_)
    rw [closure_ball _ one_ne_zero]
    simp [Metric.mem_closedBall]
  rw [← hf.circleAverage_poissonKernel_smul hw, circleAverage,
    smul_inv_smul₀ two_pi_pos.ne', intervalIntegral.integral_of_le two_pi_pos.le,
    angle, integral_map Circle.exp.continuous.measurable.aemeasurable hi.aestronglyMeasurable]
  simp only [K_eq, circleMap, Complex.ofReal_one, one_mul, zero_add, Circle.coe_exp]
  rfl

/-- The Poisson formula, expressed relative to a finite Haar measure on the circle. -/
theorem formula (ν : Measure Circle) [ν.IsHaarMeasure] (ha : ‖a‖ < 1) {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (Metric.ball 0 1)) :
    (∫ z, K a z • f z ∂ν) = ν.real univ • f (conj a) := by
  rw [Measure.isMulLeftInvariant_eq_smul ν angle, integral_smul_nnreal_measure,
    angle_formula ha hf, measureReal_nnreal_smul_apply, Measure.real, angle_mass,
    ENNReal.toReal_ofReal two_pi_pos.le, mul_smul _ (2 * π)]
  rfl

theorem kernel_moment (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (ha : ‖a‖ < 1) (k : ℕ) :
    (∫ z, K a z • (z : ℂ)^k ∂ν) = (2 * π : ℝ) • (conj a ^ k) := by
  rw [← hν]
  exact formula ν ha (f := fun z => z^k) (differentiable_id.pow k).diffContOnCl

end Thermal.Mobius
