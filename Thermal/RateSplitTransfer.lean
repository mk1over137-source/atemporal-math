/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSplitMoment

@[expose] public section

/-!
# Ordering and a uniform price for every interior count
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem splitCost_ge {γ : ℝ} {n k l : ℕ} (hγ : 0 < γ) (hg : γ < 1)
    (hn : n = k + l) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    threshold n γ ≤ splitCost n k l γ := by
  have h := splitModulus_pos hg (show (0 : ℝ) < n by exact_mod_cast (show 0 < n by omega))
  have hu : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hv : (1 : ℝ) ≤ l := by exact_mod_cast hl
  exact sub_nonneg.mp (le_trans (mul_nonneg (mul_nonneg h.le (sub_nonneg.mpr hu))
    (sub_nonneg.mpr hv)) (splitCost_gap hγ hg hn hk hl))

theorem splitCost_interior {γ : ℝ} {n k l : ℕ} (hγ : 0 < γ) (hg : γ < 1)
    (hn : n = k + l) (hk : 1 < k) (hl : 1 < l) :
    threshold n γ + splitModulus γ n ≤ splitCost n k l γ := by
  have h := splitModulus_pos hg (show (0 : ℝ) < n by exact_mod_cast (show 0 < n by omega))
  have hu : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hv : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hr := le_mul_of_one_le_right h.le (show 1 ≤ (k - 1 : ℝ) by linarith only [hu])
  have hs := le_mul_of_one_le_right (h.le.trans hr)
    (show 1 ≤ (l - 1 : ℝ) by linarith only [hv])
  linarith only [hr.trans (hs.trans (splitCost_gap hγ hg hn hk.le hl.le))]
end Thermal.Stability.Rate
