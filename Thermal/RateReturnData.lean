/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateReturnEstimate

@[expose] public section

/-!
# The retained data needed back in the original coordinates
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

/-- Evidence that a retained fit exists back in the original coordinates,
with the same separation as a fitted pair in the comparison frame. -/
def transportedFit {m : ℕ} (ν : Measure Circle) (x : ℝ)
    (Q : (Fin (m + 1) → Circle) → ℝ) : Prop :=
  ∃ (w : Circle → ℝ) (H : ℝ) (a b α β : ℂ), CircleData ν Q w ∧
    pairFit ν m w a b H ∧ H ≤ 1 / 64 ∧ ‖a‖ < 1 ∧ ‖b‖ < 1 ∧ ‖α‖ < 1 ∧ ‖β‖ < 1 ∧
    ‖pole (-south (width x)) α‖ ≤ 1 / 2 ∧ ‖pole (south (width x)) β‖ ≤ 1 / 2 ∧
    separation a b = separation α β
end Thermal.Stability.Rate
