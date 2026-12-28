module

public import FccDefectCell
import FccDefectWeights
import FccRetained

/-! P27. The local contact strain controls a majorant of the squared distance
of the gradient from the group of proper rotations. -/

public section

open Finset Metric MeasureTheory

namespace Fcc

/-- Both endpoints of a unit edge close to the integration point belong to the truncated
physical configuration. The preimage of the first endpoint is within radius two. -/
private theorem chartContact {α T B r : ℝ} {X : Finset Point} {x z i j : Point}
    {u : Point → Point} (h : chart α T B X x u) (hsmall : B * α ≤ 1 / 7)
    (hr : 1 ≤ r) (hT : 7 * r ≤ T) (hz : z ∈ ball (0 : Point) (4 * r))
    (hi : i ∈ lattice) (hj : j ∈ lattice) (hij : dist i j = 1)
    (hzi : dist i z < 2) :
    let Y := X.filter fun y => dist y x ≤ 8 * r
    u i ∈ Y ∧ u j ∈ contacts α Y (u i) ∧
      z ∈ ball (Function.invFunOn u (ball 0 T) (u i)) 2 := by
  have hmem (v : Point) (hv : v ∈ lattice) (hd : dist v z < 3) :
      v ∈ latticePatch (6 * T + 2) ∧ v ∈ ball (0 : Point) T ∧
        dist (u v) x ≤ 8 * r := by
    have hn : dist v 0 < 7 * r := by
      linarith [dist_triangle v z 0, mem_ball.mp hz]
    refine ⟨⟨hv, mem_ball.mpr (by linarith)⟩, mem_ball.mpr (by linarith), ?_⟩
    rw [dist_zero_right] at hn
    have hu := (le_of_abs_le (chartRadiusError h (v := v) (by linarith))).trans
      (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))
    linarith
  obtain ⟨hi', hit, hix⟩ := hmem i hi (by linarith)
  obtain ⟨hj', _, hjx⟩ := hmem j hj (by linarith [dist_triangle j i z, dist_comm i j])
  obtain ⟨hm, he, _⟩ := h.2.1
  have hc := mem_filter.mp (he i hi' j ⟨⟨hj, (dist_comm _ _).trans hij⟩, hj'⟩)
  refine ⟨mem_filter.mpr ⟨hm hi', hix⟩, mem_filter.mpr ⟨mem_filter.mpr ⟨hc.1, hjx⟩, hc.2⟩, ?_⟩
  rw [h.2.2.2.1.leftInvOn_invFunOn hit, mem_ball, dist_comm]
  exact hzi

/-- P27 up to the geometric rigidity estimate. The majorant depends on the chart,
but the coefficient and the admissible smallness threshold depend only on B. -/
theorem defectEstimate (B : ℝ) (hB : 0 < B) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ α T : ℝ, 0 < α → α < a → ∀ (X : Finset Point) (x : Point) (u : Point → Point),
        separated α X → chart α T B X x u → ∀ r : ℝ, 1 < r → 40 * r ≤ T →
        ∃ g : Point → ℝ, IntegrableOn g (ball 0 (4 * r)) ∧
          (∫ z in ball (0 : Point) (4 * r), g z) ≤ C * localStrain α r X x ∧
          ∀ᵐ z ∂volume.restrict (ball (0 : Point) (4 * r)),
            ∃ R : OrthogonalMap, isRotation R ∧
              ‖fderiv ℝ u z - R.toContinuousLinearEquiv.toContinuousLinearMap‖ ^ 2 ≤ g z := by
  obtain ⟨ε, K, hε, hk, hgrad⟩ := parentGradient
  have hv : 0 < volume.real (ball (0 : Point) 2) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ two_pos).ne' measure_ball_ne_top
  refine ⟨min ε (1 / 7) / B, K ^ 2 * (2 * volume.real (ball (0 : Point) 2)),
    by positivity, by positivity, ?_⟩
  intro α T _ ha X x u _ h r hr ht
  have hm : B * α < min ε (1 / 7) := by rw [mul_comm]; exact (lt_div_iff₀ hB).mp ha
  obtain ⟨hε', hsmall⟩ := lt_min_iff.mp hm
  let Y := X.filter fun y => dist y x ≤ 8 * r
  let p := Function.invFunOn u (ball 0 T)
  obtain ⟨f, hf, hn, hi, he⟩ := strainMajorant α Y p
  refine ⟨fun z => K ^ 2 * f z, (hf.const_mul _).integrableOn, ?_, ?_⟩
  · rw [integral_const_mul, mul_assoc, localStrain]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact (setIntegral_le_integral hf (Filter.Eventually.of_forall hn)).trans hi.le
  have hs : ball (0 : Point) (4 * r) ⊆ ball 0 (6 * T) := ball_subset_ball (by linarith)
  have hg := ae_mono (Measure.restrict_mono hs (le_refl volume)) (hgrad h.2.1 hε'.le)
  filter_upwards [ae_restrict_mem measurableSet_ball, hg] with z hz hz'
  have hlocal (i : Point) (hi' : i ∈ lattice) (hzi : dist i z < 2)
      (j : Point) (hj : j ∈ lattice) (hij : dist i j = 1) :
      |dist (u i) (u j) - 1| ≤ Real.sqrt (f z) := by
    obtain ⟨hy, hc, hp⟩ := chartContact h hsmall.le hr.le (by linarith) hz hi' hj hij hzi
    exact he _ hy _ hc _ hp
  obtain ⟨R, hR, hd⟩ := hz' (f z) hlocal
  refine ⟨R, hR, ?_⟩
  simpa only [mul_pow, Real.sq_sqrt (hn z)] using pow_le_pow_left₀ (norm_nonneg _) hd 2

end Fcc
