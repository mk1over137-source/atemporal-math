/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCompactScalar

@[expose] public section

/-!
# A cut with a reliable positive count
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

/-- The exceptional probability and cross cost are tested after
specifying the count. No particular side has to be a singleton yet. -/
def reliableCut {n : ℕ} (ν : Measure Circle) (P : (Fin n → Circle) → ℝ) (η : ℝ) : Prop :=
  ∃ (k l : ℕ) (I : Set Circle) (p : ℝ) (u : Circle → ℝ),
    n = k + l ∧ 0 < k ∧ 0 < l ∧ MeasurableSet I ∧
    (∫ x in (countSet n k I)ᶜ, P x ∂configBase ν n) = p ∧
    0 ≤ p ∧ p < 1 ∧ p < η ∧
    CircleData ν (retained p (countSet n k I)ᶜ P) u ∧
    restrictedCost (law ν u) I < η
end Thermal.Stability.Rate
