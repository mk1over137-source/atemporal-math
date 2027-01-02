/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSymmetric

@[expose] public section

/-!
# Moving the shift into the lower integration endpoint

Enlarging the upper endpoint to five allows the overlap estimate to be
used with a fixed endpoint independent of the width.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Set

variable {d : ℝ}

theorem shifted_integrable (hd : 0 < d) (γ : ℝ) :
    IntervalIntegrable (fun t : ℝ => (d + t) ^ (2 * γ - 2)) volume 0 π := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le pi_pos.le]
  exact (continuousOn_const.add continuousOn_id).rpow_const
    fun _ ht => Or.inl (add_pos_of_pos_of_nonneg hd ht.1).ne'

theorem widen_interval (hd : 0 < d) (hl : d ≤ 1) (γ : ℝ) :
    (∫ t in (0 : ℝ)..π, (d + t) ^ (2 * γ - 2)) ≤
      ∫ t in d..(5 : ℝ), t ^ (2 * γ - 2) := by
  have h5 : d ≤ 5 := by linarith
  have hi : IntervalIntegrable (fun t : ℝ => t ^ (2 * γ - 2)) volume d 5 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h5]
    exact continuousOn_id.rpow_const fun _ ht => Or.inl (hd.trans_le ht.1).ne'
  rw [intervalIntegral.integral_comp_add_left (fun t => t ^ (2 * γ - 2)), add_zero]
  refine intervalIntegral.integral_mono_interval le_rfl (by linarith [pi_pos])
    (by linarith [pi_le_four]) ?_ hi
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact rpow_nonneg (hd.trans ht.1).le _

end Thermal.Stability.Rate
