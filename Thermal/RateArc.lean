/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateMinorant

@[expose] public section

/-!
# An oriented arc under angular Haar measure

Use the part just after minus one in the positive angular direction.
This gives one subinterval of a full turn.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Set

variable {ν : Measure Circle} {t a b : ℝ}

/-- A full turn starting at minus one. -/
def negativeArc (t : ℝ) : Circle := (-1) * Circle.exp t

theorem negativeArc_measurable : Measurable negativeArc :=
  measurable_const.mul Circle.exp.continuous.measurable

theorem negativeArc_chord (t : ℝ) :
    dist (negativeArc t) (-1) = |2 * sin (t / 2)| := by
  have h : negativeArc t = -Circle.exp t := by simp [negativeArc]
  rw [h]
  change dist ((-Circle.exp t : Circle) : ℂ) ((-1 : Circle) : ℂ) = _
  rw [Circle.coe_neg, Circle.coe_neg, Circle.coe_one, dist_neg_neg, dist_eq_norm, Circle.coe_exp,
    mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]

theorem negativeArc_bounds (ht : 0 ≤ t) (hp : t ≤ π) :
    t / 2 ≤ dist (negativeArc t) (-1) ∧ dist (negativeArc t) (-1) ≤ t := by
  have h0 : 0 ≤ t / 2 := by positivity
  have hl := Real.mul_le_sin h0 (by linarith)
  have hc : 1 / 2 ≤ 2 / π := by rw [le_div_iff₀ pi_pos]; linarith [pi_le_four]
  rw [negativeArc_chord]
  constructor
  · linarith [le_abs_self (2 * sin (t / 2)), mul_le_mul_of_nonneg_right hc h0]
  rw [abs_mul, abs_of_pos two_pos]
  have hu := Real.abs_sin_le_abs (x := t / 2)
  rw [abs_of_nonneg h0] at hu
  linarith

variable [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)

include hν

theorem haar_eq_angle : ν = Cayley.angle := by
  have he := Measure.isMulLeftInvariant_eq_smul ν Cayley.angle
  let r := ν.haarScalarFactor Cayley.angle
  have hr : (r • Cayley.angle).real univ = 2 * π := by rw [← he, hν]
  rw [measureReal_nnreal_smul_apply, Measure.real, Cayley.angle_mass,
    ENNReal.toReal_ofReal two_pi_pos.le] at hr
  have h1 : r = 1 := by
    apply NNReal.eq
    change (r : ℝ) = 1
    exact mul_right_cancel₀ two_pi_pos.ne' (hr.trans (one_mul _).symm)
  change ν = r • Cayley.angle at he
  rwa [h1, one_smul] at he

theorem negativeArc_map :
    (volume.restrict (Ioc 0 (2 * π))).map negativeArc = ν := by
  rw [haar_eq_angle hν]
  change Measure.map ((fun z : Circle => (-1) * z) ∘ Circle.exp) _ = _
  rw [← Measure.map_map (show Measurable (fun z : Circle => (-1) * z) by fun_prop)
    Circle.exp.continuous.measurable]
  exact map_mul_left_eq_self Cayley.angle _

theorem arc_integrable {f : Circle → ℝ} (hi : Integrable f ν) (ha : 0 ≤ a) (hb : b ≤ 2 * π) :
    IntegrableOn (fun t => f (negativeArc t)) (Ioc a b) := by
  have hm := negativeArc_measurable.aemeasurable (μ := volume.restrict (Ioc 0 (2 * π)))
  rw [← negativeArc_map hν] at hi
  have h := (integrable_map_measure hi.aestronglyMeasurable hm).mp hi
  exact IntegrableOn.mono_set h (fun _ ht => ⟨ha.trans_lt ht.1, ht.2.trans hb⟩)

theorem arc_integral_le {f : Circle → ℝ} (hi : Integrable f ν) (hp : ∀ z, 0 ≤ f z)
    (ha : 0 ≤ a) (hb : b ≤ 2 * π) :
    (∫ t in Ioc a b, f (negativeArc t)) ≤ ∫ z, f z ∂ν := by
  have hm := negativeArc_measurable.aemeasurable (μ := volume.restrict (Ioc 0 (2 * π)))
  rw [← negativeArc_map hν] at hi ⊢
  rw [integral_map hm hi.aestronglyMeasurable]
  have h := (integrable_map_measure hi.aestronglyMeasurable hm).mp hi
  exact setIntegral_mono_set h (ae_of_all _ fun _ => hp _)
    (ae_of_all _ fun _ ht => ⟨ha.trans_lt ht.1, ht.2.trans hb⟩)

end Thermal.Stability.Rate
