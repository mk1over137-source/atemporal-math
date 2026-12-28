module

public import FccCharts
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod

/-! P20. Ball integrals along a segment. -/

public section

open Metric MeasureTheory Filter

namespace Fcc

/-- For a segment parameter nearer to the second endpoint,
the inverse Jacobian is at most eight in dimension three. -/
theorem lineSlice {a x : Point} {t s : ℝ} {d : Point → ℝ}
    (hi : IntegrableOn d (ball a t)) (hn : ∀ z, 0 ≤ d z)
    (hx : x ∈ ball a t) (hs : 1 / 2 ≤ s) (hu : s ≤ 1) :
    (∫ y in ball a t, d ((1 - s) • x + s • y)) ≤ 8 * ∫ z in ball a t, d z := by
  let b := (1 - s) • x
  let f := (ball a t).indicator d
  have hf : Integrable f volume := (integrable_indicator_iff measurableSet_ball).mpr hi
  have hp := measurePreserving_add_left volume b
  have hg : Integrable (fun z => f (b + z)) volume :=
    (hp.integrable_comp hf.aestronglyMeasurable).mpr hf
  have hpos : 0 < s := by linarith
  have hh := (integrable_comp_smul_iff volume _ hpos.ne').mpr hg
  have hav : ∀ y ∈ ball a t, b + s • y ∈ ball a t := fun y hy =>
    convex_ball a t hx hy (by linarith : 0 ≤ 1 - s) hpos.le (by ring)
  calc
    _ = ∫ y in ball a t, f (b + s • y) := setIntegral_congr_fun measurableSet_ball
      fun y hy => (Set.indicator_of_mem (hav y hy) d).symm
    _ ≤ ∫ y, f (b + s • y) := setIntegral_le_integral hh
      (Eventually.of_forall fun _ => Set.indicator_nonneg (fun z _ => hn z) _)
    _ = (s ^ 3)⁻¹ * ∫ z in ball a t, d z := by
      rw [Measure.integral_comp_smul_of_nonneg volume (fun z => f (b + z)) s (hR := hpos.le),
        hp.integral_comp (Homeomorph.addLeft b).measurableEmbedding f, smul_eq_mul]
      simp only [Point, finrank_euclideanSpace_fin, f, integral_indicator measurableSet_ball]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (integral_nonneg hn)
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hs 3]

end Fcc
