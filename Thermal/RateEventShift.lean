/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEventLaw

@[expose] public section

/-!
# One pair of centres for every version
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

/-- A single fitted pair with its retained deficit estimate, valid for every version
of the retained intensity and including null exceptional events. -/
def retainedFit {m : ℕ} (ν : Measure Circle) (γ c L d H p : ℝ)
    (Q : (Fin (m + 1) → Circle) → ℝ) : Prop :=
  ∃ a b : ℂ, ‖a‖ < 1 ∧ ‖b‖ < 1 ∧ ‖pole (-south d) a‖ ≤ 1 / 2 ∧
    ‖pole (south d) b‖ ≤ 1 / 2 ∧ (∃ u, CircleData ν Q u) ∧ ∀ u : Circle → ℝ, CircleData ν Q u →
    pairFit ν m u a b H ∧ threshold (m + 1) γ + c * H ≤ deficit ν γ Q u + L * (d + p)

theorem retainedFit.of_one {ν : Measure Circle} [IsFiniteMeasure ν] {m : ℕ} {γ c L d H p : ℝ}
    {Q : (Fin (m + 1) → Circle) → ℝ} {u : Circle → ℝ} {a b : ℂ}
    (du : CircleData ν Q u) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (h₁ : ‖pole (-south d) a‖ ≤ 1 / 2) (h₂ : ‖pole (south d) b‖ ≤ 1 / 2)
    (h : pairFit ν m u a b H)
    (he : threshold (m + 1) γ + c * H ≤ deficit ν γ Q u + L * (d + p)) :
    retainedFit ν γ c L d H p Q := by
  refine ⟨a, b, ha, hb, h₁, h₂, ⟨u, du⟩, ?_⟩
  intro v dv
  have hv := same_intensity du dv
  rw [deficit_intensity γ Q hv] at he
  exact ⟨h.change hv, he⟩
end Thermal.Stability.Rate
