module

public import FccCharts

/-! P27. Spread each site's directed contact strain over a fixed ball at its chosen
reference position. Integrating the sum charges each directed contact once. -/

public section

open Finset Metric MeasureTheory

namespace Fcc

/-- Each included contact gives a pointwise lower bound throughout the ball of radius two
about the chosen representative of its first endpoint. No measurability of p is needed. -/
theorem strainMajorant (α : ℝ) (Y : Finset Point) (p : Point → Point) :
    ∃ f : Point → ℝ, Integrable f ∧ (∀ z, 0 ≤ f z) ∧
      (∫ z, f z) = (2 * volume.real (ball (0 : Point) 2)) * strain α Y ∧
      ∀ i ∈ Y, ∀ j ∈ contacts α Y i, ∀ z ∈ ball (p i) 2,
        |dist i j - 1| ≤ Real.sqrt (f z) := by
  let q (i : Point) := ∑ j ∈ contacts α Y i, (dist i j - 1) ^ 2
  let h (i : Point) := (ball (p i) 2).indicator fun _ => q i
  have hn (i z : Point) : 0 ≤ h i z :=
    Set.indicator_nonneg (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) z
  have hi (i : Point) : Integrable (h i) :=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_ne_top)
  refine ⟨fun z => ∑ i ∈ Y, h i z, integrable_finsetSum _ fun i _ => hi i,
    fun z => sum_nonneg fun i _ => hn i z, ?_, ?_⟩
  · have he (i : Point) : (∫ z, h i z) = volume.real (ball (0 : Point) 2) * q i := by
      rw [show h i = (ball (p i) 2).indicator (fun _ => q i) from rfl,
        integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, measureReal_def,
        Measure.addHaar_ball_center]
      rfl
    rw [integral_finsetSum Y (f := h) (fun i _ => hi i)]
    simp only [he, ← mul_sum, strain, q]
    ring
  intro i hi' j hj z hz
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  refine le_trans ?_ (single_le_sum (f := fun k => h k z) (fun k _ => hn k z) hi')
  rw [show h i z = q i from Set.indicator_of_mem hz _]
  exact single_le_sum (f := fun k => (dist i k - 1) ^ 2) (fun _ _ => sq_nonneg _) hj

end Fcc
