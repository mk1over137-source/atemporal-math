/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEnergyScalar

@[expose] public section

/-!
# The additive cost of the pool
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

/-- Uniform additive excess for the reference pool. -/
def poolLoss (m : ℕ) := log 16384 + ((m : ℝ) ^ 2 - 1 + 2 * m) * log 16

theorem poolLoss_pos (m : ℕ) : 0 < poolLoss m := by
  have hh := log_lt_log (by norm_num : (0 : ℝ) < 16) (by norm_num : (16 : ℝ) < 16384)
  have hl := log_pos (by norm_num : (1 : ℝ) < 16)
  unfold poolLoss
  linarith only [hh, mul_nonneg (sq_nonneg (m : ℝ)) hl.le,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hl.le]
end Thermal.Stability.Rate
