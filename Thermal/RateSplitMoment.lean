/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEntropyFloor

@[expose] public section

/-!
# Quantitative separation of interior counts
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem splitCost_gap {γ : ℝ} {n k l : ℕ} (hγ : 0 < γ) (hg : γ < 1)
    (hn : n = k + l) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    splitModulus γ n * (k - 1 : ℝ) * (l - 1 : ℝ) ≤ splitCost n k l γ - threshold n γ := by
  have hu : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hv : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have h : (n : ℝ) = k + (l : ℝ) := by exact_mod_cast hn
  have he : 1 + (k - 1 : ℝ) + (l - 1 : ℝ) = n - (1 : ℝ) := by rw [h]; ring
  have hR : 1 + (k - 1 : ℝ) + (l - 1 : ℝ) ≤ n := by rw [he]; linarith only
  have t := splitAdjust_gap hγ hg zero_le_one (sub_nonneg.mpr hu) (sub_nonneg.mpr hv) hR
  rw [he, add_sub_cancel, add_sub_cancel] at t
  rw [splitCost_adjust hγ hn, threshold_adjust hγ (by omega)]
  linarith only [t]
end Thermal.Stability.Rate
