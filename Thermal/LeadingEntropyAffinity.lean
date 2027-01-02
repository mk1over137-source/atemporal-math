/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingEntropyDepth

@[expose] public section

/-!
# Poisson affinity vanishes with invariant separation
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

open Mobius

variable {ν : Measure Circle} [ν.IsHaarMeasure] {a b : ℂ}

private theorem affinity_shift (ν : Measure Circle) [ν.IsHaarMeasure]
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    affinity ν a b = affinity ν 0 (pole a b) := by
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  have hc : Continuous (fun z => poissonP 0 z * poissonP (pole a b) z) :=
    (poissonP_continuous h0).mul (poissonP_continuous (pole_inside ha hb))
  unfold affinity
  rw [(point_change ν ha).integral hc.sqrt.measurable]
  have h₁ := poissonP_move ha ha 1
  have h₂ := poissonP_move ha hb 1
  simp only [one_mul, pole_self] at h₁ h₂
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only [Pi.mul_apply]
  change movedDensity ha (poissonP a) = poissonP 0 at h₁
  change movedDensity ha (poissonP b) = poissonP (pole a b) at h₂
  rw [← h₁, ← h₂]
  have ht := congrArg₂ (· * ·) (pull_density ha (poissonP a) z) (pull_density ha (poissonP b) z)
  rw [mul_mul_mul_comm] at ht
  rw [← ht, sqrt_mul (mul_nonneg (K_pos ha z).le (K_pos ha z).le), sqrt_mul_self (K_pos ha z).le]

private theorem rotate_real (a : ℂ) : ∃ q : Circle, a * q = (‖a‖ : ℂ) := by
  by_cases h : a = 0
  · exact ⟨1, by simp [h]⟩
  have hq : ‖(‖a‖ : ℂ) / a‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr h)]
  refine ⟨⟨(‖a‖ : ℂ) / a, mem_sphere_zero_iff_norm.mpr hq⟩, ?_⟩
  change a * ((‖a‖ : ℂ) / a) = _
  field_simp

theorem affinity_radial (ν : Measure Circle) [ν.IsHaarMeasure] (a : ℂ) :
    affinity ν 0 a = affinity ν 0 (-south (1 - ‖a‖)) := by
  obtain ⟨q, hq⟩ := rotate_real a
  unfold affinity
  rw [← integral_mul_left_eq_self _ q]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [poissonP, K, south, neg_neg, sub_sub_cancel, Circle.coe_mul,
    zero_mul, ← mul_assoc, hq]
  simp only [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]

private theorem radial_bound {z : Circle} {d : ℝ} (hd : 0 < d) (hg : d ≤ 1 / 2) (hz : z ≠ 1) :
    ‖√(poissonP 0 z * poissonP (-south d) z)‖ ≤
      √(poissonP 0 1) * √3 * halfChord 1 z := by
  have h0 := (poissonP_pos (a := 0) (by simp) z).le
  have hh := sqrt_le_sqrt (north_majorants hd hg hz).2
  rw [Real.norm_of_nonneg (sqrt_nonneg _), sqrt_mul h0,
    show poissonP 0 1 = poissonP 0 z by simp [poissonP, K], mul_assoc]
  refine mul_le_mul_of_nonneg_left (hh.trans_eq ?_) (sqrt_nonneg _)
  rw [sqrt_div (by norm_num : (0 : ℝ) ≤ 3), div_eq_mul_inv, halfChord,
    rpow_neg (by positivity : 0 ≤ dist z 1), ← sqrt_eq_rpow, dist_comm]

private theorem radial_decay (ν : Measure Circle) [ν.IsHaarMeasure]
    {d : ℕ → ℝ} (hd : ∀ j, 0 < d j) (he : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun j => affinity ν 0 (-south (d j))) atTop (𝓝 0) := by
  have : NullSingletonClass ν := Weighted.haar_nullSingleton ν
  have h₀ := (show ‖(0 : ℂ)‖ < 1 by simp)
  have ht := he.eventually_lt_const one_half_pos
  have hs (j) (hj : d j < 1 / 2) : ‖-south (d j)‖ < 1 := by
    rw [norm_neg]
    exact south_interior (hd j) (by linarith only [hj])
  have hc : (0 : ℝ) = ∫ _z : Circle, (0 : ℝ) ∂ν := by simp
  rw [hc]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => √(poissonP 0 1) * √3 * halfChord 1 z) ?_ ?_
    ((halfChord_int ν 1).const_mul _) ?_
  · filter_upwards [ht] with j hj
    exact ((poissonP_continuous h₀).mul
      (poissonP_continuous (hs j hj))).sqrt.aestronglyMeasurable
  · filter_upwards [ht] with j hj
    filter_upwards [ν.ae_ne 1] with z hz
    exact radial_bound (hd j) hj.le hz
  filter_upwards [ν.ae_ne 1] with z hz
  have hl := (he.const_mul 3).div_const (dist z 1 ^ 2)
  rw [mul_zero, zero_div] at hl
  have hm : Tendsto (fun j => poissonP (-south (d j)) z) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hl
    · filter_upwards [ht] with j hj
      exact (poissonP_pos (hs j hj) z).le
    exact ht.mono fun j hj => (north_majorants (hd j) hj.le hz).1
  simpa only [mul_zero, sqrt_zero] using (hm.const_mul (poissonP 0 z)).sqrt

theorem affinity_decay (ν : Measure Circle) [ν.IsHaarMeasure] {a b : ℕ → ℂ}
    (ha : ∀ j, ‖a j‖ < 1) (hb : ∀ j, ‖b j‖ < 1)
    (hs : Tendsto (fun j => separation (a j) (b j)) atTop (𝓝 0)) :
    Tendsto (fun j => affinity ν (a j) (b j)) atTop (𝓝 0) := by
  have he (j) : 1 - ‖pole (a j) (b j)‖ ^ 2 = separation (a j) (b j) := by
    rw [← separation_shift (ha j) (ha j) (hb j), pole_self]
    simp [separation]
  have hl := (hs.const_sub 1).sqrt
  rw [sub_zero, sqrt_one] at hl
  have ht : Tendsto (fun j => ‖pole (a j) (b j)‖) atTop (𝓝 1) := by
    refine hl.congr fun j => ?_
    rw [← he j, sub_sub_cancel, sqrt_sq (norm_nonneg _)]
  have hd := ht.const_sub 1
  rw [sub_self] at hd
  refine (radial_decay ν (fun j => sub_pos.mpr (pole_inside (ha j) (hb j))) hd).congr
    fun j => ?_
  rw [affinity_shift ν (ha j) (hb j), affinity_radial ν (pole _ _)]

end Thermal.Stability.Rate.Leading
