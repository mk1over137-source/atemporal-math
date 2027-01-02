/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateArc

@[expose] public section

/-!
# Compare the singleton integral to the overlap

Use one angular branch. A smaller chord makes the nonpositive power
larger, and the inner cutoff is enlarged by a constant factor.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Set

variable {m : ℕ} {d D γ t x : ℝ} {ν : Measure Circle}

theorem window_on_arc (hD : 0 ≤ D) (ht : t ∈ Ioc (8 * D) (1 / 4)) :
    negativeArc t ∈ window D ∧ dist (negativeArc t) (-1) ≤ t := by
  obtain ⟨hl, hu⟩ := negativeArc_bounds (t := t) (by linarith [ht.1])
    (by linarith [ht.2, pi_gt_three])
  exact ⟨⟨by linarith [ht.1], hu.trans ht.2⟩, hu⟩

theorem power_on_arc (hd : 0 ≤ d) (hD : 0 < D) (hg : γ ≤ 1)
    (ht : t ∈ Ioc (8 * D) (1 / 4)) :
    d / (8 * π) * t ^ (2 * γ - 2) ≤ windowSlice d D γ (negativeArc t) := by
  obtain ⟨hz, hu⟩ := window_on_arc hD.le ht
  have hp : 0 < dist (negativeArc t) (-1) := lt_of_lt_of_le (by positivity) hz.1
  rw [windowSlice, indicator_of_mem hz]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hp hu (by linarith)) (by positivity)

theorem power_interval (hD : 0 < D) (γ : ℝ) :
    IntegrableOn (fun t => t ^ (2 * γ - 2)) (Ioc (8 * D) (1 / 4)) := by
  have hc : ContinuousOn (fun t : ℝ => t ^ (2 * γ - 2)) (Icc (8 * D) (1 / 4)) :=
    continuousOn_id.rpow_const fun _ ht => Or.inl (lt_of_lt_of_le (by positivity) ht.1).ne'
  exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

variable [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
include hν

theorem window_integral_lower (hd : 0 ≤ d) (hD : 0 < D) (h : 8 * D ≤ 1 / 4) (hg : γ ≤ 1) :
    d / (8 * π) * (∫ t in 8 * D..(1 / 4 : ℝ), t ^ (2 * γ - 2)) ≤
      ∫ z, windowSlice d D γ z ∂ν := by
  have hl : 0 ≤ 8 * D := by positivity
  have hu : 1 / 4 ≤ 2 * π := by linarith [pi_gt_three]
  have hi := windowSlice_int (ν := ν) d hD γ
  rw [intervalIntegral.integral_of_le h, ← integral_const_mul]
  exact (setIntegral_mono_on ((power_interval hD γ).const_mul _)
    (arc_integrable hν hi hl hu) measurableSet_Ioc (fun _ => power_on_arc hd hD hg)).trans
      (arc_integral_le hν hi (windowSlice_nonneg hd _ _) hl hu)

theorem window_overlap (hm : 0 < m) (hg : γ ≤ 1)
    (h : 8 * groupRadius m * width x ≤ 1 / 4) :
    (8 * π)⁻¹ * overlap γ (8 * groupRadius m) (1 / 4) x ≤
      ∫ z, windowSlice (width x) (groupRadius m * width x) γ z ∂ν := by
  have hp : 0 < width x := exp_pos _
  rw [overlap, mul_assoc 8, ← mul_assoc (8 * π)⁻¹, inv_mul_eq_div]
  rw [mul_assoc] at h
  exact window_integral_lower hν hp.le (mul_pos (groupRadius_pos hm) hp) h hg

end Thermal.Stability.Rate
