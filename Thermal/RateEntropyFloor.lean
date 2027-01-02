/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSplitModel

@[expose] public section

/-!
# Positivity of the first split
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem threshold_floor {γ : ℝ} {n : ℕ} (hγ : 0 < γ) (hg : γ < 1) (hn : 1 ≤ n) :
    splitModulus γ n * (n - 1 : ℝ) ≤ threshold n γ := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have e : 0 + 1 + (n - 1 : ℝ) = n := by ring
  have t := splitAdjust_gap hγ hg (le_refl 0) zero_le_one (sub_nonneg.mpr h) e.le
  rw [mul_one, e, splitAdjust_zero, zero_add, zero_add, zero_add] at t
  rwa [threshold_adjust hγ hn]

theorem threshold_pos {γ : ℝ} {n : ℕ} (hγ : 0 < γ) (hg : γ < 1) (hn : 1 < n) :
    0 < threshold n γ := by
  have h : (1 : ℝ) < n := by exact_mod_cast hn
  exact lt_of_lt_of_le (mul_pos (splitModulus_pos hg (zero_lt_one.trans h))
    (sub_pos.mpr h)) (threshold_floor hγ hg hn.le)
end Thermal.Stability.Rate
