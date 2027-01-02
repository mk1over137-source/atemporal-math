/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEnergyMoment

@[expose] public section

/-!
# The extra logarithm vanishes for equal masses
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem width_log_lower {x r t : ℝ} (hr : 0 < r) (h : width x ^ 2 / r ≤ t) :
    -x - log r ≤ log t := by
  have hd : 0 < width x := exp_pos _
  have hq := log_le_log (by positivity) h
  rw [log_div (by positivity) hr.ne', log_pow, width, log_exp, Nat.cast_ofNat] at hq
  linarith only [hq]

theorem extra_width {m : ℕ} {Y : ℝ} (hm : 0 < m) (h : m = 1 ∨ 1 / 16 ≤ Y) :
    -((m : ℝ) ^ 2 - 1) * log Y ≤ ((m : ℝ) ^ 2 - 1) * log 16 := by
  rcases h with rfl | h
  · norm_num
  have hl := log_le_log (by norm_num) h
  rw [log_div one_ne_zero (by norm_num), log_one] at hl
  have hi : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn : 0 ≤ (m : ℝ) ^ 2 - 1 := by nlinarith only [hi]
  linarith only [mul_le_mul_of_nonneg_left hl hn]
end Thermal.Stability.Rate
