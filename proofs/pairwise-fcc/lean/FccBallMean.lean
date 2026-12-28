module

public import FccCharts
import Mathlib.Analysis.Convex.Integral

/-! P20. Mean-square control of a rigid approximation implies a uniform bound
for its mean error on every contained half-size ball. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric

namespace Fcc

/-- The mean of a deformation on an open ball, with respect to volume. -/
def meanAt (u : Point → Point) (a : Point) (t : ℝ) : Point :=
  average (volume.restrict (ball a t)) u

/-- The mean of a centred linear isometry on the ball is zero. -/
theorem centred_zero (R : OrthogonalMap) (b : Point) (t : ℝ) :
    (⨍ z in ball b t, R (z - b)) = 0 := by
  have hm : MeasurePreserving (fun z : Point => b + b - z) volume volume :=
    (measurePreserving_add_left volume (b + b)).comp ((LinearIsometryEquiv.neg ℝ).measurePreserving)
  have h := hm.restrict_preimage (measurableSet_ball (x := b) (ε := t))
  have he : (fun z => b + b - z) ⁻¹' ball b t = ball b t := by
    ext z
    simp only [Set.mem_preimage, mem_ball, dist_eq_norm, show b + b - z - b = -(z - b) by abel,
      norm_neg]
  rw [he] at h
  have h' := h.integral_comp (MeasurableEquiv.subLeft (b + b)).measurableEmbedding
    (fun z => R (z - b))
  simp only [show ∀ z : Point, b + b - z - b = -(z - b) by intro; abel, map_neg, integral_neg]
    at h'
  let := HasUniqueDiv.of_isTorsionFree ℝ Point
  rw [setAverage_eq, neg_eq_self.mp h', smul_zero]

private theorem intRotation (R : OrthogonalMap) (a b : Point) (t : ℝ) :
    IntegrableOn (fun z => R (z - a)) (ball b t) := by
  exact (ContinuousOn.integrableOn_compact (isCompact_closedBall b t)
    (R.continuous.comp (continuous_id.sub continuous_const)).continuousOn).mono_set
      ball_subset_closedBall

private theorem rotation_mean (R : OrthogonalMap) (a b : Point) {t : ℝ} (ht : 0 < t) :
    (⨍ z in ball b t, R (z - a)) = R (b - a) := by
  have he : (fun z => R (z - a)) = (fun z => R (z - b)) + (fun _ => R (b - a)) := by
    ext1 z
    rw [Pi.add_apply, ← map_add, sub_add_sub_cancel]
  rw [he, setAverage_add (intRotation R b b t) (integrableOn_const measure_ball_lt_top.ne),
    centred_zero, zero_add,
    setAverage_const (measure_ball_pos volume b ht).ne' measure_ball_lt_top.ne]

private theorem ball_size (a b : Point) (t : ℝ) :
    volume.real (ball a (2 * t)) = 8 * volume.real (ball b t) := by
  rw [Measure.addHaar_real_ball_center volume b t, measureReal_def,
    Measure.addHaar_ball_mul_of_pos volume a (by norm_num : (0 : ℝ) < 2),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), measureReal_def]
  norm_num [Point, finrank_euclideanSpace_fin]

private theorem half_mean {f : Point → Point} {a b : Point} {t K : ℝ}
    (ht : 0 < t) (hK : 0 ≤ K) (hs : ball b t ⊆ ball a (2 * t))
    (hf : IntegrableOn f (ball b t))
    (hi : IntegrableOn (fun z => ‖f z‖ ^ 2) (ball a (2 * t)))
    (h : (⨍ z in ball a (2 * t), ‖f z‖ ^ 2) ≤ K ^ 2) :
    ‖⨍ z in ball b t, f z‖ ≤ 3 * K := by
  have hp := (measure_ball_pos volume b ht).ne'
  have hp' : 0 < volume.real (ball b t) :=
    ENNReal.toReal_pos hp measure_ball_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (ball b t)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  let : NeZero (volume.restrict (ball b t)) := ⟨mt Measure.restrict_eq_zero.mp hp⟩
  have hj : ‖⨍ z in ball b t, f z‖ ^ 2 ≤ ⨍ z in ball b t, ‖f z‖ ^ 2 :=
    (convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2).map_average_le
      (continuous_norm.pow 2).continuousOn isClosed_univ
      (Filter.Eventually.of_forall (fun _ => Set.mem_univ _)) hf (hi.mono_set hs)
  have hm := setIntegral_mono_set hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (Filter.Eventually.of_forall fun _ h => hs h)
  rw [← measure_smul_setAverage _ measure_ball_lt_top.ne,
    ← measure_smul_setAverage _ measure_ball_lt_top.ne, ball_size a b, smul_eq_mul, smul_eq_mul] at hm
  rw [mul_right_comm, mul_comm _ (volume.real _)] at hm
  have hh := (mul_le_mul_iff_right₀ hp').mp hm
  nlinarith only [hj, hh, h, sq_nonneg K, hK, norm_nonneg (⨍ z in ball b t, f z)]

/-- The mean on a contained half-radius ball follows the same rotation. -/
theorem meanComparison {u : Point → Point} {a b m : Point} {t K : ℝ} {R : OrthogonalMap}
    (ht : 0 < t) (hK : 0 ≤ K) (hs : ball b t ⊆ ball a (2 * t))
    (hu : IntegrableOn u (ball a (2 * t)))
    (hi : IntegrableOn (fun z => ‖u z - m - R (z - a)‖ ^ 2) (ball a (2 * t)))
    (h : (⨍ z in ball a (2 * t), ‖u z - m - R (z - a)‖ ^ 2) ≤ K ^ 2) :
    ‖meanAt u b t - m - R (b - a)‖ ≤ 3 * K := by
  have hc : IntegrableOn (fun _ => m) (ball b t) (volume : Measure Point) :=
    integrableOn_const measure_ball_lt_top.ne
  have hd := (hu.mono_set hs).sub hc
  have ht' := intRotation R a b t
  have hb := half_mean ht hK hs (hd.sub ht') hi h
  rw [setAverage_sub hd ht', setAverage_sub (hu.mono_set hs) hc,
    setAverage_const (measure_ball_pos volume b ht).ne' measure_ball_lt_top.ne,
    rotation_mean R a b ht] at hb
  exact hb

end Fcc
