/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateReturnTransfer

@[expose] public section

/-!
# One qualitative split on an escaping sequence
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

/-- A first split after passing to a comparison density. The width is
positive and the error budget includes its full linear price. -/
def splitAt {m : ℕ} (ν : Measure Circle) (γ ε : ℝ)
    (P : (Fin (m + 1) → Circle) → ℝ) (ρ : Circle → ℝ) : Prop :=
  ∃ (Q : (Fin (m + 1) → Circle) → ℝ) (w : Circle → ℝ) (d : ℝ),
    CircleData ν Q w ∧ deficit ν γ Q w ≤ deficit ν γ P ρ ∧
    returnsFits ν P Q ∧ 0 < d ∧ firstSplit ν Q d ε

/-- The index can depend on the accuracy. There is no rate or uniform
threshold in this premise. -/
def reachesSplit (ν : Measure Circle) (m : ℕ) (γ : ℝ) : Prop :=
  ∀ (P : ℕ → (Fin (m + 1) → Circle) → ℝ) (ρ : ℕ → Circle → ℝ),
    (∀ j, admissible ν (P j) (ρ j)) →
    Tendsto (fun j => Stability.joint ν γ (P j)) atTop atTop →
    (∀ j, deficit ν γ (P j) (ρ j) < threshold (m + 1) γ) →
    ∀ ε : ℝ, 0 < ε → ∃ j, splitAt ν γ ε (P j) (ρ j)
end Thermal.Stability.Rate
