/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTransitionAngles

@[expose] public section

/-!
# The two limiting frames and the moving cutoff
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Transition

open Cap

variable {a : ℕ → ℂ} {x t γ : ℕ → ℝ} {I : ℕ → Set Circle} {p : Circle}

/-- A side containing every sequence converging to its assigned pole. -/
structure Frame (x : ℕ → ℝ) (a : ℕ → ℂ) (I : ℕ → Set Circle) (p : Circle)
    : Prop extends Side a I p where
  depth : ∀ᶠ k in atTop, 1 - ‖a k‖ = width (x k)
  accepts : ∀ {z : ℕ → Circle}, Tendsto z atTop (𝓝 (-p)) → ∀ᶠ k in atTop, z k ∈ I k

theorem negative_frame (hx : Tendsto x atTop atTop)
    (ht : ∀ᶠ k in atTop, t k ∈ Icc (3 / 4) (5 / 4)) :
    Frame x (fun k => poleAt (x k)) (fun k => (Metric.ball (1 : Circle) (t k))ᶜ) 1 := by
  refine ⟨heavy_side hx ht, ?_, ?_⟩
  · filter_upwards [hx.eventually (eventually_ge_atTop 0)] with k hk
    rw [poleAt_norm hk, sub_sub_cancel]
  intro z hz
  have h := hz.dist (tendsto_const_nhds (x := (1 : Circle)))
  rw [distance_opposite] at h
  filter_upwards [ht, h.eventually_const_lt (by norm_num : (5 / 4 : ℝ) < 2)] with k hk hs
  exact fun he => (hk.2.trans_lt hs).not_ge (Metric.mem_ball.mp he).le

theorem positive_frame (hx : Tendsto x atTop atTop)
    (ht : ∀ᶠ k in atTop, t k ∈ Icc (3 / 4) (5 / 4)) :
    Frame x (fun k => -poleAt (x k)) (fun k => Metric.ball (1 : Circle) (t k)) (-1) := by
  refine ⟨singleton_side hx ht, ?_, ?_⟩
  · filter_upwards [hx.eventually (eventually_ge_atTop 0)] with k hk
    rw [norm_neg, poleAt_norm hk, sub_sub_cancel]
  intro z hz
  rw [neg_neg, tendsto_iff_dist_tendsto_zero] at hz
  filter_upwards [ht, hz.eventually_lt_const (by norm_num : (0 : ℝ) < 3 / 4)] with k hk hs
  exact Metric.mem_ball.mpr (hs.trans_le hk.1)

variable {b : ℂ} {z : Circle} {d : ℝ}

theorem den_depth (b : ℂ) (z : Circle) : 1 - ‖b‖ ≤ den b z := by
  have h := norm_sub_norm_le (z : ℂ) (conj b)
  rw [Circle.norm_coe, Complex.norm_conj, norm_numerator] at h
  exact h

theorem den_chord (hr : Cap.radial b p) (z : Circle) :
    |den b z - dist z p| ≤ 1 - ‖b‖ := by
  have h := abs_norm_sub_norm_le ((z : ℂ) - conj b) ((z : ℂ) - (p : ℂ))
  rw [norm_numerator, sub_sub_sub_cancel_left, norm_sub_rev (p : ℂ) (conj b)] at h
  change |den b z - dist (z : ℂ) (p : ℂ)| ≤ _
  rw [Complex.dist_eq]
  exact h.trans hr


theorem sample_den_bound (hr : Cap.radial b p) (he : 1 - ‖b‖ = d) (hd : 0 < d)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (g u : ℝ) :
    d + phase g d u ≤ 5 * den b (sample p s g d u) := by
  have h := phase_range g hd u
  have hu := (negativeArc_bounds h.1 h.2).1
  rw [← arc_dist p hs, ← show sample p s g d u = arc p s (phase g d u) by rfl] at hu
  have hl := hr.den_lower (sample p s g d u)
  have hw := den_depth b (sample p s g d u)
  linarith only [he, hu, hl, hw]

theorem sample_zero (p : Circle) (s : ℝ) {u : ℝ}
    (hγ : Tendsto γ atTop (𝓝 (1 / 2))) (hx : Tendsto x atTop atTop)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun k => sample p s (γ k) (width (x k)) u) atTop (𝓝 p) := by
  have h := (tendsto_const_nhds (x := p)).mul
    (Circle.exp.continuous.continuousAt.tendsto.comp ((phase_zero hγ hx hu).const_mul s))
  simpa only [sample, arc, Function.comp_apply, mul_zero, Circle.exp_zero, mul_one] using h

private theorem sinc_chord {v : ℝ} (hv : 0 < v) :
    dist (negativeArc v) (-1) / v = |Real.sinc (v / 2)| := by
  rw [negativeArc_chord, Real.sinc_of_ne_zero (half_pos hv).ne',
    ← abs_of_pos hv, ← abs_div]
  simp only [abs_of_pos hv]
  congr 1
  ring

theorem sample_chord (p : Circle) {u s : ℝ} (hs : s = 1 ∨ s = -1)
    (hγ : Tendsto γ atTop (𝓝 (1 / 2))) (hx : Tendsto x atTop atTop)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun k => dist (sample p s (γ k) (width (x k)) u) p /
      phase (γ k) (width (x k)) u) atTop (𝓝 1) := by
  have h := (Real.continuous_sinc.continuousAt.tendsto.comp
    ((phase_zero hγ hx hu).div_const 2)).abs
  rw [zero_div, Real.sinc_zero, abs_one] at h
  refine h.congr' ?_
  filter_upwards with k
  rw [sample, arc_dist p hs, sinc_chord (phase_pos _ (show 0 < width (x k) from exp_pos _) hu)]
  rfl

end Thermal.Stability.Rate.Leading.Transition
