/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.HarmonicEstimates

/-!
# Smoothness and sup bounds for harmonic functions

Facts about classically harmonic functions (`InnerProductSpace.HarmonicOnNhd`) on open cubes
needed for the harmonic rigidity lemma:

* `Harmonic.exists_cutoff_C2`: a global `C²` function agreeing with `w` on the cube of radius
  `3r/4`;
* `Harmonic.abs_le_integral_of_harmonic`: sup bound `|w(y)| ≤ C r⁻ⁿ ∫_{cube} |w|` (a consequence of
  the mean value property `mean_value_bump`);
* `Harmonic.contDiffOn_of_harmonic`: harmonic functions are `C^∞`.

The code was written by Claude Sonnet 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff

noncomputable section

namespace Rigidity
namespace Harmonic

open Rigidity.Mollifier

variable {n : ℕ}

/-- A global `C²` function agreeing with the harmonic function `w` on the smaller cube
`x₀ + (-3r/4, 3r/4)ⁿ`, bounded by `|w|` and compactly supported in the cube. -/
lemma exists_cutoff_C2 {w : E n → ℝ} {x₀ : E n} {r : ℝ} (hr : 0 < r)
    (hw : InnerProductSpace.HarmonicOnNhd w (cube x₀ r)) :
    ∃ wt : E n → ℝ, ContDiff ℝ 2 wt ∧ HasCompactSupport wt ∧
      (∀ x ∈ cube x₀ (3 * r / 4), wt x = w x) ∧
      (∀ x, ‖wt x‖ ≤ (cube x₀ r).indicator (fun x => ‖w x‖) x) := by
  set r₁ : ℝ := 3 * r / 4 with hr₁
  set r₂ : ℝ := 7 * r / 8 with hr₂
  have h12 : r₁ < r₂ := by rw [hr₁, hr₂]; linarith only [hr]
  have hr₁0 : 0 ≤ r₁ := by rw [hr₁]; positivity
  set χ : E n → ℝ := cutoff x₀ r₁ r₂ with hχ
  set wt : E n → ℝ := fun x => χ x * w x with hwt
  have hwt_smooth : ContDiff ℝ 2 wt := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ cube x₀ r
    · exact ((cutoff_contDiff x₀ r₁ r₂).contDiffAt.of_le (by simp)).mul (hw x hx).1
    · have : ∃ i, r ≤ |x i - x₀ i| := by
        simpa [cube, not_lt] using hx
      obtain ⟨i, hi⟩ := this
      have hev : ∀ᶠ x' in 𝓝 x, r₂ < |x' i - x₀ i| := by
        refine (isOpen_lt continuous_const (by fun_prop)).mem_nhds ?_
        change r₂ < |x i - x₀ i|
        rw [hr₂]; linarith only [hr, hi]
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hev] with x' hx'
      simp [hwt, hχ, cutoff_eq_zero_of h12 hr₁0 hx'.le]
  refine ⟨wt, hwt_smooth, ?_, ?_, ?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_ccube x₀ r₂) ?_
    intro x hx
    by_contra hxc
    apply hx
    have : ∃ i, r₂ < |x i - x₀ i| := by
      simpa [ccube, not_le] using hxc
    obtain ⟨i, hi⟩ := this
    simp [hwt, hχ, cutoff_eq_zero_of h12 hr₁0 hi.le]
  · intro x hx
    simp [hwt, hχ, cutoff_eq_one h12 hr₁0 (fun i => (hx i).le)]
  · intro x
    by_cases hx : x ∈ cube x₀ r
    · rw [Set.indicator_of_mem hx]
      change ‖χ x * w x‖ ≤ ‖w x‖
      rw [norm_mul, Real.norm_of_nonneg (cutoff_nonneg x₀ r₁ r₂ x)]
      calc _ ≤ 1 * ‖w x‖ := by
            gcongr; exact cutoff_le_one x₀ r₁ r₂ x
        _ = ‖w x‖ := one_mul _
    · have : ∃ i, r ≤ |x i - x₀ i| := by
        simpa [cube, not_lt] using hx
      obtain ⟨i, hi⟩ := this
      have hi' : r₂ ≤ |x i - x₀ i| := by rw [hr₂]; linarith only [hr, hi]
      simp [hx, hwt, hχ, cutoff_eq_zero_of h12 hr₁0 hi']

lemma ball_subset_cube_aux {x₀ y : E n} {r : ℝ} (hy : y ∈ cube x₀ (r / 2)) :
    closedBall y (r / 4) ⊆ cube x₀ (3 * r / 4) := by
  intro z hz
  have := mem_cube_of_dist hy (s := r / 4) (by simpa [dist_comm] using hz)
  convert this using 2
  ring

/-- Representation of a harmonic function near a point as a smoothed integrable function. -/
lemma harmonic_eq_smoothed [NeZero n] {w : E n → ℝ} {x₀ : E n} {r : ℝ} (hr : 0 < r)
    (hw : InnerProductSpace.HarmonicOnNhd w (cube x₀ r)) :
    ∃ wt : E n → ℝ, Integrable wt ∧ (∀ x, ‖wt x‖ ≤ (cube x₀ r).indicator (fun x => ‖w x‖) x) ∧
      ∀ y ∈ cube x₀ (r / 2),
        w y = ((r / 4) ^ n * bumpMass n)⁻¹ * smoothed (r / 4) wt y := by
  obtain ⟨wt, hsm, hcs, hcube, hbd⟩ := exists_cutoff_C2 hr hw
  have hR : 0 < r / 4 := by positivity
  have hZ := bumpMass_pos (n := n)
  refine ⟨wt, hsm.continuous.integrable_of_hasCompactSupport hcs, hbd, ?_⟩
  intro y hy
  have hΔ : ∀ x ∈ closedBall y (r / 4), Laplacian.laplacian wt x = 0 := by
    intro x hx
    have hx' := ball_subset_cube_aux hy hx
    have h : wt =ᶠ[𝓝 x] w := by
      filter_upwards [(isOpen_cube x₀ (3 * r / 4)).mem_nhds hx'] with x' hx'' using hcube x' hx''
    rw [(InnerProductSpace.laplacian_congr_nhds h).eq_of_nhds]
    have : x ∈ cube x₀ r := cube_mono x₀ (by linarith) hx'
    exact (hw x this).2.eq_of_nhds
  have h1 := smoothed_eq_of_harmonic hsm y hR hΔ
  rw [h1, hcube y (ball_subset_cube_aux hy (mem_closedBall_self hR.le))]
  field_simp

/-- **Sup bound for harmonic functions** from the `L¹` norm on a cube. -/
theorem abs_le_integral_of_harmonic [NeZero n] {w : E n → ℝ} {x₀ : E n} {r : ℝ} (hr : 0 < r)
    (hw : InnerProductSpace.HarmonicOnNhd w (cube x₀ r)) (hint : IntegrableOn w (cube x₀ r))
    {y : E n} (hy : y ∈ cube x₀ (r / 2)) :
    |w y| ≤ fbSup / ((r / 4) ^ n * bumpMass n) * ∫ x in cube x₀ r, |w x| := by
  obtain ⟨wt, hwi, hbd, hrep⟩ := harmonic_eq_smoothed hr hw
  have hR : 0 < r / 4 := by positivity
  have hZ := bumpMass_pos (n := n)
  have hc : 0 < ((r / 4) ^ n * bumpMass n) := by positivity
  rw [hrep y hy, abs_mul, abs_of_pos (inv_pos.2 hc)]
  have hkern : ∀ t : E n, |kern (r / 4) t| ≤ fbSup := by
    intro t
    unfold kern bump
    rw [abs_of_nonneg (fb_nonneg _)]
    exact fb_le _
  have hs : |smoothed (r / 4) wt y| ≤ fbSup * ∫ x, ‖wt x‖ := by
    unfold smoothed
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (g := fun x => fbSup * ‖wt x‖) (hwi.norm.const_mul _)
      (Eventually.of_forall fun x => ?_)).trans (by rw [integral_const_mul])
    calc ‖wt x * kern (r / 4) (y - x)‖ = |wt x| * |kern (r / 4) (y - x)| := by
          rw [norm_mul, Real.norm_eq_abs (kern _ _), Real.norm_eq_abs (wt x)]
      _ ≤ |wt x| * fbSup := by gcongr; exact hkern _
      _ = ‖wt x‖ * fbSup := by rw [Real.norm_eq_abs]
      _ = fbSup * ‖wt x‖ := mul_comm _ _
  have hI : Integrable ((cube x₀ r).indicator fun x => ‖w x‖) :=
    (integrable_indicator_iff (isOpen_cube x₀ r).measurableSet).2 hint.norm
  have hle : ∫ x, ‖wt x‖ ≤ ∫ x in cube x₀ r, |w x| := by
    calc ∫ x, ‖wt x‖ ≤ ∫ x, (cube x₀ r).indicator (fun x => ‖w x‖) x :=
          integral_mono hwi.norm hI hbd
      _ = ∫ x in cube x₀ r, ‖w x‖ := integral_indicator (isOpen_cube x₀ r).measurableSet
      _ = _ := by simp
  have hf : 0 ≤ fbSup := fbSup_nonneg
  calc ((r / 4) ^ n * bumpMass n)⁻¹ * |smoothed (r / 4) wt y|
      ≤ ((r / 4) ^ n * bumpMass n)⁻¹ * (fbSup * ∫ x in cube x₀ r, |w x|) := by
        gcongr
        exact hs.trans (by gcongr)
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- Harmonic functions are smooth. -/
theorem contDiffOn_of_harmonic {f : E n → ℝ} {U : Set (E n)} (hU : IsOpen U)
    (hf : InnerProductSpace.HarmonicOnNhd f U) : ContDiffOn ℝ ∞ f U := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : f = fun _ => f 0 := funext fun x => by rw [Subsingleton.elim x 0]
    rw [this]; exact contDiffOn_const
  have : NeZero n := ⟨hn.ne'⟩
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set s : ℝ := ε / (2 * n) with hs
  have hs0 : 0 < s := by positivity
  have hcube : cube x s ⊆ U := by
    intro z hz
    apply hball
    rw [mem_ball, dist_eq_norm]
    have := norm_le_of_forall_abs_le (z - x) (M := s) hs0.le (fun i => (hz i).le)
    have h2 : (n : ℝ) * s = ε / 2 := by rw [hs]; field_simp
    linarith
  obtain ⟨wt, hwi, -, hrep⟩ := harmonic_eq_smoothed hs0 (hf.mono hcube)
  have hcd : ContDiff ℝ ∞ (fun y => ((s / 4) ^ n * bumpMass n)⁻¹ * smoothed (s / 4) wt y) := by
    refine contDiff_const.mul ?_
    exact contDiff_conv hwi.locallyIntegrable (kern_contDiff _)
      (kern_hasCompactSupport (by positivity))
  refine hcd.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_cube x (s / 2)).mem_nhds
    (by intro i; simp only [sub_self, abs_zero]; positivity)] with y hy
  exact hrep y hy

end Harmonic
end Rigidity
