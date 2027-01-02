/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateRelativeMain

@[expose] public section

/-!
# When the singleton threshold is zero
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem threshold_single (γ : ℝ) : threshold 1 γ = 0 := by
  have h : dysonCost 0 γ = 0 := by simp [dysonCost, angleCost]
  simp [threshold, h]

theorem threshold_at_one {n : ℕ} (hn : 0 < n) : threshold n 1 = 0 := by
  have h := split_factorial (show n = 1 + (n - 1) by omega)
  rw [Nat.choose_one_right] at h
  rw [threshold, dysonCost_one, dysonCost_one, dysonCost_one, h,
    Nat.cast_sub hn, Nat.cast_one]
  ring

end Thermal.Stability.Rate
