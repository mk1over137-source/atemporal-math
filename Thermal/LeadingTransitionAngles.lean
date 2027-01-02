/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTransitionEscape

@[expose] public section

/-!
# Two orientations at the marked coordinate
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Transition

open Cap

variable {ν : Measure Circle} [ν.IsHaarMeasure] {g d s t : ℝ}

/-- Parametrization of a semicircle in either orientation. -/
def arc (p : Circle) (s t : ℝ) : Circle := p * Circle.exp (s * t)

theorem arc_measurable (p : Circle) (s : ℝ) : Measurable (arc p s) := by
  unfold arc
  fun_prop

theorem arc_dist (p : Circle) (hs : s = 1 ∨ s = -1) (t : ℝ) :
    dist (arc p s t) p = dist (negativeArc t) (-1) := by
  rw [arc]
  rw [negativeArc_chord]
  change dist (((p * Circle.exp (s * t)) : Circle) : ℂ) (p : ℂ) = _
  rw [dist_eq_norm, Circle.coe_mul, ← mul_sub_one, norm_mul, Circle.norm_coe, one_mul,
    Circle.coe_exp, mul_comm (↑(s * t) : ℂ),
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  rcases hs with rfl | rfl
  · rw [one_mul]
  rw [neg_one_mul, neg_div, Real.sin_neg, mul_neg, abs_neg]

private theorem split_angle {f : ℝ → ℝ} (hf : IntegrableOn f (Ioc 0 (2 * π)))
    (hper : Function.Periodic f (2 * π)) :
    (∫ t in Ioc 0 (2 * π), f t) =
      (∫ t in Icc 0 π, f t) + ∫ t in Icc 0 π, f (-t) := by
  have hp : π ≤ 2 * π := by linarith [pi_pos]
  have h₁ := (intervalIntegrable_iff_integrableOn_Ioc_of_le pi_pos.le).mpr
    (hf.mono_set (Ioc_subset_Ioc le_rfl hp))
  have h₂ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hp).mpr
    (hf.mono_set (Ioc_subset_Ioc pi_pos.le le_rfl))
  have he (t : ℝ) : f (-t) = f (2 * π - t) := by
    rw [sub_eq_neg_add, hper]
  simp_rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le pi_pos.le,
    ← intervalIntegral.integral_of_le two_pi_pos.le, he, intervalIntegral.integral_comp_sub_left,
    sub_zero, show 2 * π - π = π by ring, intervalIntegral.integral_add_adjacent_intervals h₁ h₂]

theorem circle_integral (hν : ν.real univ = 2 * π) (p : Circle) {f : Circle → ℝ}
    (hf : Integrable f ν) :
    (∫ z, f z ∂ν) = (∫ t in Icc 0 π, f (arc p 1 t)) + ∫ t in Icc 0 π, f (arc p (-1) t) := by
  have hm : Measurable (fun t : ℝ => p * Circle.exp t) := by fun_prop
  have he : (volume.restrict (Ioc 0 (2 * π))).map (fun t => p * Circle.exp t) = ν := by
    rw [haar_eq_angle hν]
    change Measure.map ((fun z : Circle => p * z) ∘ Circle.exp) _ = _
    rw [← Measure.map_map (show Measurable (fun z : Circle => p * z) by fun_prop)
      Circle.exp.continuous.measurable]
    exact map_mul_left_eq_self Cayley.angle p
  rw [← he] at hf ⊢
  have hi := (integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable).mp hf
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable]
  have hp : Function.Periodic (fun t => f (p * Circle.exp t)) (2 * π) :=
    fun r => congrArg (fun z => f (p * z)) (Circle.periodic_exp r)
  simpa only [Function.comp_apply, arc, one_mul, neg_one_mul] using split_angle hi hp

/-- Point sampled from the appropriate angular quantile. -/
def sample (p : Circle) (s g d u : ℝ) := arc p s (phase g d u)

theorem sample_meas (p : Circle) (s g : ℝ) (hd : 0 < d) : Measurable (sample p s g d) :=
  (arc_measurable p s).comp (phase_meas g hd)

end Thermal.Stability.Rate.Leading.Transition
