/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSequenceTransfer

@[expose] public section

/-!
# One hit per sequence at each accuracy gives a uniform tail
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem reachesSplit_iff {ν : Measure Circle} {m : ℕ} {γ : ℝ} :
    reachesSplit ν m γ ↔ ∀ ε : ℝ, 0 < ε → ∃ T : ℝ,
      ∀ (P : (Fin (m + 1) → Circle) → ℝ) (ρ : Circle → ℝ),
        admissible ν P ρ → T ≤ Stability.joint ν γ P →
        deficit ν γ P ρ < threshold (m + 1) γ → splitAt ν γ ε P ρ := by
  constructor
  · intro hit ε he
    by_contra fail
    have bad (j : ℕ) : ∃ (P : (Fin (m + 1) → Circle) → ℝ) (ρ : Circle → ℝ),
        admissible ν P ρ ∧ (j : ℝ) ≤ Stability.joint ν γ P ∧
        deficit ν γ P ρ < threshold (m + 1) γ ∧ ¬ splitAt ν γ ε P ρ := by
      by_contra! h
      exact fail ⟨j, h⟩
    choose P ρ hd ht hg no using bad
    have div := tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
    obtain ⟨j, hj⟩ := hit P ρ hd div hg ε he
    exact no j hj
  intro h P ρ d div gap ε he
  obtain ⟨T, hT⟩ := h ε he
  obtain ⟨j, hj⟩ := (div.eventually (eventually_ge_atTop T)).exists
  exact ⟨j, hT (P j) (ρ j) (d j) hj (gap j)⟩
end Thermal.Stability.Rate
