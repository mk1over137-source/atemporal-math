/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import LogGas.Line
public import Thermal.Above
public import Thermal.Chords
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

/-!
# Angle measure and the Cayley Jacobian

Use the angular parametrization of LogGas.Line. The angle reference has mass
two pi, and the product change of variables is proved on measurable boxes.
-/

open MeasureTheory LogGas Real Set
open scoped ENNReal

noncomputable section

namespace Thermal.Cayley

/-- Pushforward of ordinary angle measure on a single period. -/
def angle : Measure Circle := (volume.restrict (Ioc 0 (2 * π))).map Circle.exp

theorem angle_mass : angle univ = ENNReal.ofReal (2 * π) := by
  rw [angle, Measure.map_apply Circle.exp.continuous.measurable MeasurableSet.univ]
  simp

instance angle_haar : angle.IsHaarMeasure := by
  have hl : angle.IsMulLeftInvariant := by
    constructor
    intro z
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    refine Measure.ext_of_lintegral _ fun g hg => ?_
    have hm : Measurable (fun y : Circle => Circle.exp s * y) := by fun_prop
    have hg' : Measurable (fun y : Circle => g (Circle.exp s * y)) := hg.comp hm
    rw [lintegral_map hg hm, angle, lintegral_map hg' Circle.exp.continuous.measurable,
      lintegral_map hg Circle.exp.continuous.measurable]
    have hper (x : ℝ) : g (Circle.exp (x + 2 * π)) = g (Circle.exp x) :=
      congrArg g (Circle.periodic_exp x)
    simpa only [Circle.exp_add, mul_comm (Circle.exp s)] using
      setLIntegral_add_right (f := fun x => g (Circle.exp x)) hper s
  exact Measure.isHaarMeasure_of_isCompact_nonempty_interior angle univ isCompact_univ
    (by simp) (by rw [angle_mass]; exact (ENNReal.ofReal_pos.mpr two_pi_pos).ne')
    (by rw [angle_mass]; exact ENNReal.ofReal_ne_top)

/-- Stereographic circle coordinate with angle $2\arctan x$. -/
def point (x : ℝ) : Circle := Circle.exp (cayley x)

/-- Angular inverse on the image, defined arbitrarily at the missing point. -/
def back (z : Circle) : ℝ := tan ((z : ℂ).arg / 2)

/-- Length Jacobian. -/
def jac (x : ℝ) : ℝ := 2 / (1 + x ^ 2)

theorem measurable_point : Measurable point := Circle.exp.continuous.measurable.comp measurable_cayley

theorem measurable_back : Measurable back := by
  have h : Measurable (fun t : ℝ => tan (t / 2)) := by
    simp only [tan_eq_sin_div_cos]
    fun_prop
  exact h.comp (Complex.measurable_arg.comp Circle.measurable_coe)

theorem measurable_jac : Measurable jac := by unfold jac; fun_prop

theorem jac_pos (x : ℝ) : 0 < jac x := div_pos two_pos (one_add_sq_pos x)

theorem back_point (x : ℝ) : back (point x) = x := by
  have h : cayley x ∈ Ioo (-π) π := image_cayley ▸ mem_image_of_mem cayley (mem_univ x)
  rw [back, point, Circle.arg_exp h.1 h.2.le, cayley, mul_div_cancel_left₀ _ two_ne_zero,
    tan_arctan]

theorem log_jac (x : ℝ) : log (jac x) = log 2 - 2 * bodyLog x := by
  rw [jac, log_div two_ne_zero (one_add_sq_pos x).ne', bodyLog]
  ring

theorem kernel {x y : ℝ} (hne : x ≠ y) :
    -log (dist (point x) (point y)) =
      -log (dist x y) - (log (jac x) + log (jac y)) / 2 := by
  have h : log (dist (point x) (point y)) = chordLog (cayley x - cayley y) := by
    rw [← show dist ((point x : Circle) : ℂ) (point y : ℂ) = dist (point x) (point y) from rfl,
      dist_eq_norm]
    exact (chordLog_eq_log_norm _ _).symm
  rw [h, chordLog_cayley_sub hne, Real.dist_eq, log_jac, log_jac]
  ring

theorem angle_map : (volume.withDensity fun x => ENNReal.ofReal (jac x)).map point = angle := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have hg' : Measurable (fun x => g (point x)) := hg.comp measurable_point
  rw [lintegral_map hg measurable_point, angle, lintegral_map hg Circle.exp.continuous.measurable,
    lintegral_withDensity_eq_lintegral_mul _ measurable_jac.ennreal_ofReal
      hg']
  exact (lintegral_cayley (g := fun t => g (Circle.exp t))
    (fun t => congrArg g (Circle.periodic_exp t))).symm

theorem integrable_jac : Integrable jac := by
  simpa [jac, div_eq_mul_inv] using! integrable_inv_one_add_sq.const_mul (2 : ℝ)

variable {n : ℕ}

/-- Apply the Cayley map coordinatewise. -/
def points (x : Fin n → ℝ) : Fin n → Circle := point ∘ x

/-- The inverse of the coordinatewise Cayley map on its image. -/
def coords (z : Fin n → Circle) : Fin n → ℝ := back ∘ z

/-- Total length Jacobian on configurations. -/
def det (x : Fin n → ℝ) : ℝ := ∏ i, jac (x i)

theorem measurable_points : Measurable (points (n := n)) :=
  measurable_pi_iff.mpr fun i => measurable_point.comp (measurable_pi_apply i)

theorem measurable_coords : Measurable (coords (n := n)) :=
  measurable_pi_iff.mpr fun i => measurable_back.comp (measurable_pi_apply i)

theorem measurable_det : Measurable (det (n := n)) :=
  Finset.measurable_prod _ fun i _ => measurable_jac.comp (measurable_pi_apply i)

theorem coords_points (x : Fin n → ℝ) : coords (points x) = x :=
  funext fun i => back_point (x i)

theorem det_pos (x : Fin n → ℝ) : 0 < det x := Finset.prod_pos fun _ _ => jac_pos _

theorem log_det (x : Fin n → ℝ) : log (det x) = ∑ i, log (jac (x i)) :=
  Real.log_prod fun _ _ => (jac_pos _).ne'

/-- The weighted product volume agrees on boxes with the product of the
one-dimensional Jacobian measures. The calculation uses real Fubini. -/
theorem pi_jac :
    Measure.pi (fun _ : Fin n => volume.withDensity fun x => ENNReal.ofReal (jac x)) =
    (Measure.pi fun _ : Fin n => (volume : Measure ℝ)).withDensity
      (fun x => ENNReal.ofReal (det x)) := by
  have : IsFiniteMeasure (volume.withDensity fun x => ENNReal.ofReal (jac x)) := by
    apply isFiniteMeasure_withDensity
    rw [← ofReal_integral_eq_lintegral_ofReal integrable_jac (ae_of_all _ fun x => (jac_pos x).le)]
    exact ENNReal.ofReal_ne_top
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  have hi (i : Fin n) : Integrable jac (volume.restrict (s i)) := integrable_jac.restrict
  have h (i : Fin n) : (volume.withDensity fun x => ENNReal.ofReal (jac x)) (s i) =
      ENNReal.ofReal (∫ x in s i, jac x) := by
    rw [withDensity_apply _ (hs i)]
    exact (ofReal_integral_eq_lintegral_ofReal (hi i) (ae_of_all _ fun x => (jac_pos x).le)).symm
  have ht : Integrable det (Measure.pi fun i => volume.restrict (s i)) :=
    Integrable.fintype_prod (f := fun _ => jac) hi
  rw [← ofReal_integral_eq_lintegral_ofReal ht (ae_of_all _ fun x => (det_pos x).le)]
  simp only [h, det, integral_fintype_prod_eq_prod]
  exact ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg fun x => (jac_pos x).le

theorem angle_pi :
    ((Measure.pi fun _ : Fin n => (volume : Measure ℝ)).withDensity
      fun x => ENNReal.ofReal (det x)).map points = Measure.pi fun _ : Fin n => angle := by
  rw [← pi_jac]
  have : SigmaFinite ((volume.withDensity fun x => ENNReal.ofReal (jac x)).map point) := by
    rw [angle_map]
    infer_instance
  have h := Measure.pi_map_pi (μ := fun _ : Fin n =>
    volume.withDensity fun x => ENNReal.ofReal (jac x)) (f := fun _ => point)
    (fun _ => measurable_point.aemeasurable)
  simpa only [angle_map] using! h

end Thermal.Cayley
