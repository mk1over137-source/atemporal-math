module

public import FccBallMean

/-! P20. Compare means on dyadic subballs down to an arbitrary continuity scale. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric

namespace Fcc

/-- The mean-square affine displacement estimate on every construction ball. -/
def squareFit (T d : ℝ) (u : Point → Point) : Prop :=
  ∀ (a : Point) (t : ℝ), 0 < t → ball a t ⊆ ball 0 (6 * T) →
    IntegrableOn u (ball a t) ∧ ∃ R : OrthogonalMap, isRotation R ∧
      let err := fun z => ‖u z - meanAt u a t - R (z - a)‖ ^ 2
      IntegrableOn err (ball a t) ∧ (⨍ z in ball a t, err z) ≤ (d * t) ^ 2

private theorem meanNear {u : Point → Point} {a : Point} {t ε : ℝ}
    (ht : 0 < t) (hu : IntegrableOn u (ball a t))
    (he : ∀ z ∈ ball a t, dist (u z) (u a) ≤ ε) :
    dist (u a) (meanAt u a t) ≤ ε := by
  have hc : IntegrableOn (fun _ => u a) (ball a t) (volume : Measure Point) :=
    integrableOn_const measure_ball_lt_top.ne
  have hp := (measure_ball_pos volume a ht).ne'
  have hp' : 0 < volume.real (ball a t) :=
    ENNReal.toReal_pos hp measure_ball_lt_top.ne
  have h : ‖⨍ z in ball a t, (u - fun _ : Point => u a) z‖ ≤ ε := by
    rw [setAverage_eq, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hp',
      mul_comm]
    exact norm_setIntegral_le_of_norm_le_const measure_ball_lt_top fun z hz =>
      (dist_eq_norm (u z) (u a)).symm.trans_le (he z hz)
  rw [setAverage_sub hu hc, setAverage_const hp measure_ball_lt_top.ne] at h
  rw [dist_comm, dist_eq_norm]
  exact h

private theorem meanStep {T d t : ℝ} {u : Point → Point} {a : Point}
    (hd : 0 ≤ d) (hu : squareFit T d u) (ht : 0 < t) (hs : ball a t ⊆ ball 0 (6 * T)) :
    dist (meanAt u a (t / 2)) (meanAt u a t) ≤ 3 * (d * t) := by
  obtain ⟨hi, R, -, hj, hk⟩ := hu a t ht hs
  have h : 2 * (t / 2) = t := by ring
  have hx := meanComparison (R := R) (m := meanAt u a t) (a := a) (b := a) (half_pos ht)
    (mul_nonneg hd ht.le) (ball_subset_ball (by linarith)) (by rw [h]; exact hi)
    (by rw [h]; exact hj) (by rw [h]; exact hk)
  simpa only [dist_eq_norm, sub_self, map_zero, sub_zero] using hx

private theorem meanBound {T d t : ℝ} {u : Point → Point} {a : Point}
    (hd : 0 ≤ d) (hu : squareFit T d u) (hc : ContinuousOn u (ball 0 (6 * T)))
    (ht : 0 < t) (hs : ball a t ⊆ ball 0 (6 * T)) :
    dist (u a) (meanAt u a t) ≤ 6 * d * t := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hca := hc.continuousAt (isOpen_ball.mem_nhds (hs (mem_ball_self ht)))
  obtain ⟨δ, hδ, he⟩ := Metric.continuousAt_iff.mp hca ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hδ ht) (by norm_num : (1 : ℝ) / 2 < 1)
  replace hn := (lt_div_iff₀ ht).mp hn
  induction n generalizing t with
  | zero =>
    simp only [pow_zero, one_mul] at hn
    have h := meanNear ht (hu a t ht hs).1 fun z hz => (he ((mem_ball.mp hz).trans hn)).le
    exact h.trans (le_add_of_nonneg_left (by positivity))
  | succ n ih =>
    have hh := ih (half_pos ht) ((ball_subset_ball (half_le_self ht.le)).trans hs)
      (by rw [pow_succ] at hn; linarith)
    refine (dist_triangle _ (meanAt u a (t / 2)) _).trans ?_
    linarith only [meanStep hd hu ht hs, hh]

/-- Single-point P20 bounds from the averaged displacement estimate. -/
theorem estimatesOfFit {T α C : ℝ} {u : Point → Point} (hα : 0 ≤ α) (hC : 0 ≤ C)
    (hu : squareFit T (C * α) u) (hc : ContinuousOn u (ball 0 (6 * T))) :
    ballEstimates α T (24 * C) u := by
  intro a t ht hs
  obtain ⟨hi, R, hR, hj, hk⟩ := hu a t ht hs
  have hn := meanBound (mul_nonneg hC hα) hu hc ht hs
  refine ⟨hi, hn.trans ?_, R, hR, hj, hk.trans ?_⟩
  · nlinarith only [mul_nonneg (mul_nonneg hC hα) ht.le]
  apply pow_le_pow_left₀ (by positivity)
  nlinarith only [mul_nonneg (mul_nonneg hC hα) ht.le]

private theorem fitAtHalf {T d t : ℝ} {u : Point → Point} {a b : Point}
    (hd : 0 ≤ d) (hu : squareFit T d u) (hc : ContinuousOn u (ball 0 (6 * T)))
    (ht : 0 < t) (hs : ball a (2 * t) ⊆ ball 0 (6 * T))
    (hb : ball b t ⊆ ball a (2 * t)) {R : OrthogonalMap}
    (hi : IntegrableOn (fun z =>
      ‖u z - meanAt u a (2 * t) - R (z - a)‖ ^ 2) (ball a (2 * t)))
    (hk : (⨍ z in ball a (2 * t), ‖u z - meanAt u a (2 * t) - R (z - a)‖ ^ 2) ≤
      (d * (2 * t)) ^ 2) :
    dist (u b) (meanAt u a (2 * t) + R (b - a)) ≤ 12 * d * t := by
  have hn := meanBound hd hu hc ht (hb.trans hs)
  have hm := meanComparison ht (by positivity) hb (hu a (2 * t) (by positivity) hs).1 hi hk
  refine (dist_triangle _ (meanAt u b t) _).trans ?_
  rw [dist_eq_norm (meanAt u b t), ← sub_sub]
  linarith only [hn, hm]

/-- Distortion at every pair of points, with a constant independent of scale. -/
theorem distortionOfFit {T d : ℝ} {u : Point → Point} (hd : 0 ≤ d)
    (hu : squareFit T d u) (hc : ContinuousOn u (ball 0 (6 * T)))
    (a : Point) (ha : a ∈ ball (0 : Point) T) (b : Point) (hb : b ∈ ball (0 : Point) T) :
    |dist (u a) (u b) - dist a b| ≤ 24 * d * dist a b := by
  by_cases h : a = b
  · simp [h]
  have ht := dist_pos.mpr h
  have hs : ball a (2 * dist a b) ⊆ ball (0 : Point) (6 * T) := by
    apply ball_subset_ball'
    linarith [mem_ball.mp ha, mem_ball.mp hb, dist_triangle_right a b 0]
  obtain ⟨-, R, -, hi, hk⟩ := hu a _ (by positivity) hs
  have hx := fitAtHalf hd hu hc ht hs (ball_subset_ball (by linarith)) hi hk
  have hy := fitAtHalf hd hu hc ht hs
    (ball_subset_ball' (x := b) (by rw [dist_comm b]; linarith)) hi hk
  let m := meanAt u a (2 * dist a b)
  simp only [sub_self, map_zero, add_zero] at hx
  have he : dist m (m + R (b - a)) = dist a b := by
    rw [dist_self_add_right, R.norm_map, ← dist_eq_norm, dist_comm]
  have h₁ := dist_triangle4_right (u a) (u b) m (m + R (b - a))
  have h₂ := dist_triangle4_left (u a) (u b) m (m + R (b - a))
  rw [he] at h₁ h₂
  exact abs_sub_le_iff.mpr ⟨by linarith only [hx, hy, h₁], by linarith only [hx, hy, h₂]⟩

end Fcc
