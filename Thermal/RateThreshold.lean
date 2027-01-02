/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSplitTransfer

@[expose] public section

/-!
# The singleton equality cases
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem splitCost_eq_iff {γ : ℝ} {n k l : ℕ} (hγ : 0 < γ) (hg : γ < 1)
    (hn : n = k + l) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    splitCost n k l γ = threshold n γ ↔ k = 1 ∨ l = 1 := by
  constructor
  · intro he
    by_contra! h
    have hu : 1 < k := by omega
    have hv : 1 < l := by omega
    have hp := splitModulus_pos hg (show (0 : ℝ) < n by exact_mod_cast (show 0 < n by omega))
    linarith only [hp, he, splitCost_interior hγ hg hn hu hv]
  · rintro (h | h)
    · rw [h, show l = n - 1 by omega]
      exact splitCost_one_left _ _
    · rw [splitCost_comm hγ hn, h, show k = n - 1 by omega]
      exact splitCost_one_left _ _
end Thermal.Stability.Rate
