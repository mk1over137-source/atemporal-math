/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateAngular

@[expose] public section

/-!
# Closing the surplus estimate

The overlap multiplier is fixed before the depth is chosen. At and
below the transition this proves the full lower trial input.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {m : ℕ} {γ x : ℝ} {ν : Measure Circle}

/-- Multiplier for a single angular branch and a single label. -/
def overlapCoeff (m : ℕ) (γ : ℝ) : ℝ := extraCoeff m γ * ((8 * π)⁻¹ * (13 / 16))

theorem overlapCoeff_pos (m : ℕ) (γ : ℝ) : 0 < overlapCoeff m γ :=
  mul_pos (extraCoeff_pos m γ) (by positivity)

variable [ν.IsHaarMeasure] (hν : ν.real Set.univ = 2 * π)
include hν

theorem aboveCore_overlap (hm : 0 < m) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (hx : 0 ≤ x) (h : 8 * groupRadius m * width x ≤ 1 / 4) :
    aboveCore ν m γ (poleAt_internal hx)
      (overlapCoeff m γ * overlap γ (8 * groupRadius m) (1 / 4) x) := by
  have hb : ‖south (width x)‖ < 1 := by
    change ‖-poleAt x‖ < 1
    rw [norm_neg]
    exact poleAt_internal hx
  have hD : groupRadius m * width x ≤ 1 := by linarith
  have h0 := aboveCore_of_window hν hm hb hD hγ hg
  have le := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (window_overlap hν hm hg h) (by norm_num : (0 : ℝ) ≤ 13 / 16))
    (extraCoeff_pos m γ).le
  have he : overlapCoeff m γ * overlap γ (8 * groupRadius m) (1 / 4) x =
      extraCoeff m γ * ((8 * π)⁻¹ * overlap γ (8 * groupRadius m) (1 / 4) x * (13 / 16)) := by
    unfold overlapCoeff
    ring
  rw [he]
  simpa only [south, poleAt, neg_neg] using h0.mono le

theorem surplus_proved (hm : 0 < m) (hγ : 0 ≤ γ) (hg : γ ≤ 1) :
    surplus ν m γ := by
  apply surplus_of_overlap (mul_pos (by norm_num : (0 : ℝ) < 8) (groupRadius_pos hm))
    (by norm_num : (0 : ℝ) < 1 / 4) (overlapCoeff_pos m γ)
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    width_small (8 * groupRadius m) (by norm_num : (0 : ℝ) < 1 / 4)] with x hx he
  exact ⟨hx, aboveCore_overlap hν hm hγ hg hx he.le⟩

theorem rawTrials_through_half (hm : 0 < m) (hγ : 0 < γ) (hg : γ ≤ 1 / 2) :
    rawTrials ν (m + 1) γ :=
  rawTrials_of_surplus hν hm hγ hg (surplus_proved hν hm hγ.le (by linarith))

theorem trials_through_half (hm : 0 < m) (hγ : 0 < γ) (hg : γ ≤ 1 / 2) :
    trials ν (m + 1) γ :=
  trials_of_rawTrials (Nat.succ_pos _) hγ (rawTrials_through_half hν hm hγ hg)

theorem sharpOrder_through_half (hm : 0 < m) (hγ : 0 < γ) (hg : γ ≤ 1 / 2)
    (events : alongEvents ν (m + 1) γ) : sharpOrder ν (m + 1) γ :=
  sharpOrder_of_alongEvents_trials hν (Nat.succ_pos _) hγ (by linarith) events
    (trials_through_half hν hm hγ hg)

end Thermal.Stability.Rate
