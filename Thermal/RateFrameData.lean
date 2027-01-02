/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateAngularMain

@[expose] public section

/-!
# A fitted cut before balancing
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

/-- The two restriction errors with arbitrary reference poles. -/
def cutError (ν : Measure Circle) (m : ℕ) (S : Set Circle) (u : Circle → ℝ) (a b : ℂ) :=
  (∫ z, |S.indicator u z - poissonP a z| ∂ν) +
    ∫ z, |Sᶜ.indicator u z - m * poissonP b z| ∂ν

/-- One cut, its wrong-count probability and the errors in the retained
intensity, all in the same frame. No width is charged at this stage. -/
def diskSplit {m : ℕ} (ν : Measure Circle) (P : (Fin (m + 1) → Circle) → ℝ)
    (a b : ℂ) (B : ℝ) : Prop :=
  ‖a‖ < 1 ∧ ‖b‖ < 1 ∧ ∃ (S : Set Circle) (q : ℝ) (u : Circle → ℝ), MeasurableSet S ∧
    (∫ x in badCount (m + 1) S, P x ∂configBase ν (m + 1)) = q ∧ 0 ≤ q ∧ q < 1 ∧
    CircleData ν (retained q (badCount (m + 1) S) P) u ∧
    2 * (m + 1 : ℝ) * q + cutError ν m S u a b ≤ B
end Thermal.Stability.Rate
