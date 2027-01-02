/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.Cayley
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# Integrability of the inverse square-root chord

It suffices to compare with the real power on a half-period and reflect.
The integral is the same at every center, by Haar invariance.
-/

open Real MeasureTheory Set

noncomputable section

namespace Thermal.Poisson

private theorem chord (t : ℝ) :
    dist 1 (Circle.exp t) = |2 * sin (t / 2)| := by
  rw [dist_comm]
  change dist (Circle.exp t : ℂ) 1 = _
  rw [dist_eq_norm, Circle.coe_exp, mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs]

private theorem singular_half :
    IntervalIntegrable (fun t => dist 1 (Circle.exp t) ^ (-(1 / 2 : ℝ))) volume 0 π := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le pi_pos.le]
  have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le pi_pos.le).mp
    (intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2)) (by norm_num) (a := 0))
  refine (h.const_mul ((2 / π) ^ (-(1 / 2 : ℝ)))).mono'
    (by exact Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht' := ht.1
  have hsin := mul_le_sin (half_pos ht').le (div_le_div_of_nonneg_right ht.2 zero_le_two)
  rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg dist_nonneg _),
    ← mul_rpow (by positivity) ht'.le, chord]
  exact rpow_le_rpow_of_nonpos (by positivity)
    (le_trans (by linarith) (le_abs_self _)) (by norm_num)

private theorem singular_one (ν : Measure Circle) [ν.IsHaarMeasure] :
    Integrable (fun y : Circle => dist 1 y ^ (-(1 / 2 : ℝ))) ν := by
  rw [Measure.isMulLeftInvariant_eq_smul ν Cayley.angle]
  apply Integrable.smul_measure_nnreal
  rw [Cayley.angle, integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop))
    Circle.exp.continuous.measurable.aemeasurable]
  let g (t : ℝ) := dist 1 (Circle.exp t) ^ (-(1 / 2 : ℝ))
  have hper : Function.Periodic g (2 * π) := fun t => by simp only [g, Circle.periodic_exp t]
  have h := hper.intervalIntegrable_iff (t₁ := 0) (t₂ := -π)
  rw [zero_add, show -π + 2 * π = π by ring,
    intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le] at h
  apply h.mpr
  refine IntervalIntegrable.trans ?_ singular_half
  have hn : ∀ t, g (-t) = g t := by
    intro t
    simp [g, chord, neg_div, sin_neg]
  have he : IntervalIntegrable (fun t => g (0 - t)) volume (0 - π) (0 - 0) :=
    singular_half.symm.comp_sub_left 0
  simpa only [zero_sub, sub_self, hn] using he

private theorem dist_rotate (x y : Circle) : dist 1 (x⁻¹ * y) = dist x y := by
  have h : dist (x * 1) (x * (x⁻¹ * y)) = dist 1 (x⁻¹ * y) := by
    change dist ((x : ℂ) * 1) ((x : ℂ) * ↑(x⁻¹ * y)) = dist 1 ((x⁻¹ * y : Circle) : ℂ)
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, Circle.norm_coe, one_mul]
  simpa using h.symm

theorem singular_integrable (ν : Measure Circle) [ν.IsHaarMeasure] (x : Circle) :
    Integrable (fun y => dist x y ^ (-(1 / 2 : ℝ))) ν := by
  simpa only [dist_rotate] using (singular_one ν).comp_mul_left x⁻¹

theorem integral_singular (ν : Measure Circle) [ν.IsHaarMeasure] (x : Circle) :
    (∫ y, dist x y ^ (-(1 / 2 : ℝ)) ∂ν) = ∫ y, dist 1 y ^ (-(1 / 2 : ℝ)) ∂ν := by
  simpa only [dist_rotate] using integral_mul_left_eq_self
    (μ := ν) (fun y : Circle => dist 1 y ^ (-(1 / 2 : ℝ))) x⁻¹

end Thermal.Poisson
