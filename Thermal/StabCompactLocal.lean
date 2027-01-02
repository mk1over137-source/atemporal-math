/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.StabCompactBound
public import Thermal.StabTangentWeak

@[expose] public section

/-!
# Uniform control of local mass

For fixed r, a finite family of continuous functions dominates all short arcs
of chord radius r. Their integrals under Haar measure are O(√r). This gives
uniform control of local mass for the tail of a weakly converging sequence.
-/

open MeasureTheory Real Set Filter Topology

noncomputable section

namespace Thermal.Stability.Cutoff

open Poisson

variable {ν : Measure Circle} [ν.IsHaarMeasure] {c r : ℝ}

private def bump (r : ℝ) (x y : Circle) := max 0 (min 1 (3 - dist x y / r))

private theorem bump_continuous (r : ℝ) (x : Circle) : Continuous (bump r x) := by
  unfold bump
  fun_prop

private theorem bump_bound (hr : 0 < r) {x y : Circle} (hd : 0 < dist x y) :
    bump r x y ≤ 2 * √r * dist x y ^ (-(1 / 2 : ℝ)) := by
  unfold bump
  refine max_le (by positivity) ?_
  rcases le_or_gt (3 * r) (dist x y) with h | h
  · apply min_le_of_right_le
    exact (sub_nonpos.mpr ((le_div_iff₀ hr).mpr h)).trans (by positivity)
  apply min_le_of_left_le
  rw [rpow_neg hd.le, ← sqrt_eq_rpow, ← div_eq_mul_inv, le_div_iff₀ (sqrt_pos_of_pos hd)]
  nlinarith only [sq_sqrt hr.le, sq_sqrt hd.le, h, sqrt_nonneg (dist x y), sqrt_nonneg r, hr]

private theorem bump_mass (ν : Measure Circle) [ν.IsHaarMeasure] (hr : 0 < r) (x : Circle) :
    (∫ y, bump r x y ∂ν) ≤ 2 * √r * chordMass ν := by
  let _ := Weighted.haar_nullSingleton ν
  have hi : Integrable (bump r x) ν :=
    (bump_continuous r x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := integral_mono_ae hi ((singular_integrable ν x).const_mul (2 * √r))
    ((ν.ae_ne x).mono fun _ hy => bump_bound hr (dist_pos.mpr hy.symm))
  rw [integral_const_mul, integral_singular] at h
  exact h

omit [ν.IsHaarMeasure] in
private theorem bump_product {ρ : Circle → ℝ} (hi : Integrable ρ ν) (r : ℝ) (x : Circle) :
    Integrable (fun y => ρ y * bump r x y) ν := by
  apply hi.mul_bdd (bump_continuous r x).aestronglyMeasurable (c := 1)
  refine ae_of_all _ fun y => ?_
  rw [Real.norm_of_nonneg (show 0 ≤ bump r x y from le_max_left _ _)]
  exact max_le zero_le_one (min_le_left _ _)

omit [ν.IsHaarMeasure] in
private theorem local_le_bump {ρ : Circle → ℝ} (hi : Integrable ρ ν)
    (h0 : ∀ y, 0 ≤ ρ y) (hr : 0 < r) {x z : Circle} (hz : dist z x < r) :
    localMass ν ρ r z ≤ ∫ y, ρ y * bump r x y ∂ν := by
  refine integral_mono (local_integrable hi r z) (bump_product hi r x) fun y => ?_
  by_cases h : dist z y < r
  · have hd : dist x y / r ≤ 2 := by
      rw [div_le_iff₀ hr]
      rw [dist_comm z x] at hz
      linarith [dist_triangle x z y]
    have he : bump r x y = 1 := by
      rw [bump, min_eq_left (by linarith : 1 ≤ 3 - dist x y / r), max_eq_right zero_le_one]
    simp only [ite_eq_left h, he, mul_one, le_refl]
  simp only [ite_eq_right h]
  exact mul_nonneg (h0 y) (le_max_left _ _)

/-- Weak convergence of the relative perturbation to zero bounds the mass
of every short arc, uniformly in its centre. -/
theorem eventual_local_mass {ρ : ℕ → Circle → ℝ} (hi : ∀ j, Integrable (ρ j) ν)
    (h0 : ∀ j x, 0 ≤ ρ j x) (hc : 0 < c) (hr : 0 < r)
    (hw : ∀ h : Circle → ℝ, Continuous h →
      Tendsto (fun j => ∫ x, (ρ j x - c) / c * h x ∂ν) atTop (𝓝 0)) :
    ∀ᶠ j in atTop, ∀ z, localMass ν (ρ j) r z ≤ c * √r * (1 + 2 * chordMass ν) := by
  have h (x : Circle) :
      ∀ᶠ j in atTop, (∫ y, ρ j y * bump r x y ∂ν) ≤ c * √r * (1 + 2 * chordMass ν) := by
    have ht := hw _ (bump_continuous r x)
    filter_upwards [ht.eventually (gt_mem_nhds (sqrt_pos_of_pos hr))] with j hj
    change (∫ y, (ρ j y - c) / c * bump r x y ∂ν) < √r at hj
    have hb : Integrable (bump r x) ν :=
      (bump_continuous r x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp_rw [div_mul_eq_mul_div, sub_mul, integral_div, integral_sub (bump_product (hi j) r x)
      (hb.const_mul c), integral_const_mul] at hj
    rw [div_lt_iff₀ hc] at hj
    linarith only [hj, mul_le_mul_of_nonneg_left (bump_mass ν hr x) hc.le]
  obtain ⟨t, ht⟩ := finite_cover_nhds (U := fun x : Circle => Metric.ball x r)
    (fun x => Metric.ball_mem_nhds x hr)
  filter_upwards [(eventually_all_finset t).mpr fun x _ => h x] with j hj z
  have hz := mem_univ z
  rw [← ht] at hz
  obtain ⟨x, hx, hz'⟩ := mem_iUnion₂.mp hz
  exact (local_le_bump (hi j) (h0 j) hr (Metric.mem_ball.mp hz')).trans (hj x hx)

end Thermal.Stability.Cutoff
