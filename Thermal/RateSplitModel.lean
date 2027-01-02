/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEntropyTransfer

@[expose] public section

/-!
# The adjusted expression for a fixed count
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem splitCost_adjust {γ : ℝ} {n k l : ℕ} (hγ : 0 < γ) (hn : n = k + l) :
    splitCost n k l γ = splitAdjust γ n - splitAdjust γ k - splitAdjust γ l := by
  rw [splitCost, dysonCost_adjust n hγ, dysonCost_adjust k hγ, dysonCost_adjust l hγ,
    split_factorial hn, hn, Nat.cast_add]
  ring

theorem splitCost_comm {γ : ℝ} {n k l : ℕ} (hγ : 0 < γ) (hn : n = k + l) :
    splitCost n k l γ = splitCost n l k γ := by
  rw [splitCost_adjust hγ hn, splitCost_adjust hγ (show n = l + k by omega)]
  ring

theorem splitCost_one_left (n : ℕ) (γ : ℝ) :
    splitCost n 1 (n - 1) γ = threshold n γ := by
  rw [splitCost, Nat.choose_one_right, threshold]

theorem threshold_adjust {γ : ℝ} {n : ℕ} (hγ : 0 < γ) (hn : 1 ≤ n) :
    threshold n γ = splitAdjust γ n - splitAdjust γ 1 - splitAdjust γ (n - 1 : ℝ) := by
  rw [← splitCost_one_left, splitCost_adjust hγ (show n = 1 + (n - 1) by omega),
    Nat.cast_sub hn, Nat.cast_one]
end Thermal.Stability.Rate
