module

public import FccPoincareLine
import Mathlib.Analysis.Convex.Integral

/-! P20. From the chord estimates to a mean-square estimate on a ball. -/

public section

open Finset MeasureTheory Metric

namespace Fcc

/-- The finite closed pieces give continuity on a compact set containing the open ball. -/
private theorem compactExtension {a : Point} {t : ℝ} {u : Point → Point}
    (h : finitePieces a t u) :
    ∃ K : Set Point, IsCompact K ∧ ball a t ⊆ K ∧ ContinuousOn u K := by
  obtain ⟨I, A, b, _, ha, hc⟩ := finiteDescriptions h
  let H (i : I) := convexHull ℝ (i.val : Set Point)
  have hk (i : I) : IsCompact (H i) := i.val.finite_toSet.isCompact_convexHull ℝ
  refine ⟨⋃ i, H i, isCompact_iUnion hk, ?_,
    (locallyFinite_of_finite H).continuousOn_iUnion (fun i => (hk i).isClosed) ?_⟩
  · intro z hz
    obtain ⟨S, hs, hg⟩ := hc z hz
    exact Set.mem_iUnion.mpr ⟨⟨S, hs⟩, hg⟩
  intro i
  have hh : Continuous (fun z => b i + A i z) :=
    continuous_const.add (A i.val).continuous_of_finiteDimensional
  exact hh.continuousOn.congr (fun z hz => ha _ i.property z hz)

/-- Apply Jensen in the second endpoint, clearing the denominator by the volume. -/
private theorem meanPair {a : Point} {t : ℝ} {f : Point → Point}
    (hf : IntegrableOn f (ball a t)) (v : Point)
    (hi : IntegrableOn (fun y => ‖v - f y‖ ^ 2) (ball a t)) :
    volume.real (ball a t) * ‖v - meanAt f a t‖ ^ 2 ≤
      ∫ y in ball a t, ‖v - f y‖ ^ 2 := by
  rcases le_or_gt t 0 with ht | ht
  · simp [ball_eq_empty.mpr ht]
  have hp := (measure_ball_pos volume a ht).ne'
  let : IsFiniteMeasure (volume.restrict (ball a t)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  let : NeZero (volume.restrict (ball a t)) := ⟨mt Measure.restrict_eq_zero.mp hp⟩
  have hv : IntegrableOn (fun _ => v) (ball a t) := integrableOn_const measure_ball_ne_top
  have hj : ‖⨍ y in ball a t, ((fun _ : Point => v) - f) y‖ ^ 2 ≤
      ⨍ y in ball a t, ‖v - f y‖ ^ 2 :=
    (convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2).map_average_le
      (continuous_norm.pow 2).continuousOn isClosed_univ
      (Filter.Eventually.of_forall (fun _ => Set.mem_univ _)) (hv.sub hf) hi
  rw [setAverage_sub hv hf, setAverage_const hp measure_ball_ne_top] at hj
  rw [← measure_smul_setAverage _ measure_ball_ne_top, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hj measureReal_nonneg

/-- Bound the centred residual by the integrated chord estimates. -/
theorem displacementBound {a : Point} {t C : ℝ} {u : Point → Point} (R : OrthogonalMap)
    (h : finitePieces a t u) {G : Point → Point → ℝ}
    (hi : ∀ x ∈ ball a t, IntegrableOn (G x) (ball a t))
    (hj : IntegrableOn (fun x => ∫ y in ball a t, G x y) (ball a t))
    (he : ∀ x ∈ ball a t, ∀ y ∈ ball a t,
      ‖(u x - R (x - a)) - (u y - R (y - a))‖ ^ 2 ≤ C * G x y) :
    let H := fun x => ‖u x - meanAt u a t - R (x - a)‖ ^ 2
    IntegrableOn u (ball a t) ∧ IntegrableOn H (ball a t) ∧
      volume.real (ball a t) * (∫ x in ball a t, H x) ≤
        C * ∫ x in ball a t, ∫ y in ball a t, G x y := by
  intro H
  obtain ⟨K, hk, hs, hu⟩ := compactExtension h
  let r (x : Point) := R (x - a)
  have hr : ContinuousOn r K :=
    (R.continuous.comp (continuous_id.sub continuous_const)).continuousOn
  have hiu := (hu.integrableOn_compact hk (μ := volume)).mono_set hs
  have hir := (hr.integrableOn_compact hk (μ := volume)).mono_set hs
  have hm : meanAt (u - r) a t = meanAt u a t := by
    unfold meanAt
    change (⨍ x in ball a t, (u - r) x) = ⨍ x in ball a t, u x
    rw [setAverage_sub hiu hir, show (⨍ x in ball a t, r x) = 0 from centred_zero R a t,
      sub_zero]
  have hH : ContinuousOn H K :=
    ((hu.sub continuousOn_const).sub hr).norm.pow 2
  have hI := (hH.integrableOn_compact hk (μ := volume)).mono_set hs
  refine ⟨hiu, hI, ?_⟩
  rw [← integral_const_mul, ← integral_const_mul]
  refine setIntegral_mono_on (Integrable.const_mul hI _)
    (Integrable.const_mul hj _) measurableSet_ball ?_
  intro x hx
  have hc : ContinuousOn (fun y => ‖(u - r) x - (u - r) y‖ ^ 2) K :=
    (continuousOn_const.sub (hu.sub hr)).norm.pow 2
  have hh := (hc.integrableOn_compact hk (μ := volume)).mono_set hs
  have hJ := meanPair (hiu.sub hir) ((u - r) x) hh
  rw [hm, Pi.sub_apply, sub_right_comm] at hJ
  refine hJ.trans ?_
  rw [← integral_const_mul]
  exact setIntegral_mono_on hh (Integrable.const_mul (hi x hx) _) measurableSet_ball (he x hx)

end Fcc
