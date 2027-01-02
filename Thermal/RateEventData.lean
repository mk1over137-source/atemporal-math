/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateGroupEstimate

@[expose] public section

/-!
# Fitted data for an event in a comparison frame

Only the positive exceptional mass branch asks for two fitted
profiles. The retained deficit bound is required in both branches.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

/-- The geometric information and the retained deficit bound before
estimating the signed potential and the exceptional integral. -/
def mainFit {m : ℕ} (ν : Measure Circle) (γ c L x H p : ℝ)
    (P : (Fin (m + 1) → Circle) → ℝ) (ρ : Circle → ℝ)
    (E : Set (Fin (m + 1) → Circle)) : Prop :=
  let Q y := (1 - p)⁻¹ * Eᶜ.indicator P y
  (p = 0 ∧ threshold (m + 1) γ + c * H ≤ deficit ν γ P ρ + L * width x) ∨
  (0 < p ∧ ∀ u : Circle → ℝ, CircleData ν Q u →
    threshold (m + 1) γ + c * H ≤ deficit ν γ Q u + L * (width x + p) ∧
    ∃ a b : ℂ, ‖a‖ < 1 ∧ ‖b‖ < 1 ∧ ‖pole (-south (width x)) a‖ ≤ 1 / 2 ∧
      ‖pole (south (width x)) b‖ ≤ 1 / 2 ∧ pairFit ν m u a b H)
end Thermal.Stability.Rate
