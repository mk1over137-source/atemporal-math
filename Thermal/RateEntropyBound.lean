/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEntropyScalar

@[expose] public section

/-!
# A quantitative increment inequality
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem splitAdjust_gap {γ x r s R : ℝ} (hγ : 0 < γ) (hg : γ < 1)
    (hx : 0 ≤ x) (hr : 0 ≤ r) (hs : 0 ≤ s) (hR : x + r + s ≤ R) :
    splitModulus γ R * r * s ≤
      splitAdjust γ x + splitAdjust γ (x + r + s) - splitAdjust γ (x + r) -
        splitAdjust γ (x + s) := by
  have h := increment_pair (splitAdjust_convex hγ hg) hx hr hs hR
  linarith only [h]

theorem splitAdjust_zero (γ : ℝ) : splitAdjust γ 0 = 0 := by
  simp [splitAdjust]
end Thermal.Stability.Rate
