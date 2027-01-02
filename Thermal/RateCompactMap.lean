/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCompactLaw

@[expose] public section

/-!
# Passing a first split through a comparison
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem splitAt.pull {ν : Measure Circle} {m : ℕ} {γ ε : ℝ}
    {P Q : (Fin (m + 1) → Circle) → ℝ} {ρ u : Circle → ℝ}
    (h : splitAt ν γ ε Q u) (hd : deficit ν γ Q u ≤ deficit ν γ P ρ)
    (ht : returnsFits ν P Q) : splitAt ν γ ε P ρ := by
  obtain ⟨R, w, d, dw, he, hr, hp, hs⟩ := h
  exact ⟨R, w, d, dw, he.trans hd, ht.trans hr, hp, hs⟩
end Thermal.Stability.Rate
