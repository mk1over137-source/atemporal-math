/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RatePoleLimit

@[expose] public section

/-!
# Rescaling an additive profile error

Use a positive scale T which dominates the width. After rescaling, the
error density enters linearly. It need not be bounded.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {δ K d T e p s : ℝ}

theorem power_le_add_one (hδ : 0 ≤ δ) (hl : δ ≤ 1) (hp : 0 ≤ p) :
    p ^ δ ≤ 1 + p := by
  rcases le_total p 1 with h | h
  · exact (rpow_le_one hp h hδ).trans (le_add_of_nonneg_right hp)
  · exact (rpow_le_self_of_one_le h hl).trans (le_add_of_nonneg_left zero_le_one)

theorem rescaled_error (hδ : 0 ≤ δ) (hl : δ ≤ 1) (hk : 0 ≤ K) (hd : 0 ≤ d)
    (ht : 0 < T) (h : d ≤ T) (he : 0 ≤ e) :
    (K * d + e) ^ δ ≤ T ^ δ * (1 + K + e / T) := by
  have hu : K * d + e ≤ T * (K + e / T) := by
    rw [mul_add, mul_div_cancel₀ _ ht.ne', mul_comm T K]
    exact add_le_add_left (mul_le_mul_of_nonneg_left h hk) _
  refine (rpow_le_rpow (by positivity) hu hδ).trans ?_
  rw [mul_rpow ht.le (by positivity), add_assoc]
  exact mul_le_mul_of_nonneg_left (power_le_add_one hδ hl (by positivity)) (by positivity)

theorem split_tilt_power (hδ : 0 ≤ δ) (hl : δ ≤ 1) (hk : 0 ≤ K) (hd : 0 ≤ d)
    (ht : 0 < T) (h : d ≤ T) (he : 0 ≤ e) (hp : 0 ≤ p) (hs : 0 ≤ s)
    (hu : s ≤ K * (p + d) + e) :
    s ^ δ ≤ K ^ δ * p ^ δ + T ^ δ * (1 + K + e / T) := by
  rw [mul_add, add_assoc] at hu
  refine (rpow_le_rpow hs hu hδ).trans
    ((rpow_add_le_add_rpow (by positivity) (by positivity) hδ hl).trans ?_)
  rw [mul_rpow hk hp]
  exact add_le_add le_rfl (rescaled_error hδ hl hk hd ht h he)

end Thermal.Stability.Rate
