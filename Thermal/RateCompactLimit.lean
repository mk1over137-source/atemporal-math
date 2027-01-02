/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCompactTransfer

@[expose] public section

/-!
# An axial criterion on escaping sequences
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

/-- Find one index for each prescribed accuracy. A comparison
frame must carry fitted data back to the original law. -/
def reachesAxis (ν : Measure Circle) (m : ℕ) (γ : ℝ) : Prop :=
  ∀ (P : ℕ → (Fin (m + 1) → Circle) → ℝ) (ρ : ℕ → Circle → ℝ),
    (∀ j, admissible ν (P j) (ρ j)) →
    Tendsto (fun j => Stability.joint ν γ (P j)) atTop atTop →
    (∀ j, deficit ν γ (P j) (ρ j) < threshold (m + 1) γ) →
    ∀ δ : ℝ, 0 < δ → ∃ (j : ℕ) (Q : (Fin (m + 1) → Circle) → ℝ) (u : Circle → ℝ),
      CircleData ν Q u ∧ deficit ν γ Q u ≤ deficit ν γ (P j) (ρ j) ∧
      returnsFits ν (P j) Q ∧ axisReady ν Q u δ

theorem reachesSplit_of_axis {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {γ : ℝ}
    (hν : ν.real Set.univ = 2 * π) (hm : 0 < m)
    (hγ : 0 < γ) (hg : γ < 1) (h : reachesAxis ν m γ) : reachesSplit ν m γ := by
  intro P ρ d hj hf ε he
  obtain ⟨δ, hδ, hs⟩ := splitAt_of_axis hν hm hγ hg he
  obtain ⟨j, Q, u, du, hd, hr, ha⟩ := h P ρ d hj hf δ hδ
  exact ⟨j, (hs Q u du (hd.trans (hf j).le) ha).pull hd hr⟩
end Thermal.Stability.Rate
