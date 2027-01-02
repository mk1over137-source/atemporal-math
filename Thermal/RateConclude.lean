/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateAbsorption
public import Thermal.RateTransfer
public import Thermal.RateRecovery
public import Thermal.RateReduction

@[expose] public section

/-!
# The entropy tail from the two estimates on finite laws
-/

open MeasureTheory

noncomputable section

namespace Thermal.Stability.Rate

/-- For fixed parameters, only the upper and lower estimates for actual
laws remain. The scalar inequalities are proved without extra hypotheses. -/
theorem sharpOrder_of_cuts_trials {ν : Measure Circle} {n : ℕ} {γ : ℝ}
    (hγ : 0 < γ) (h1 : γ < 1) (hc : cuts ν n γ) (ht : trials ν n γ) :
    sharpOrder ν n γ :=
  assemble (absorption_proved γ hγ h1) (transfer_proved γ hγ h1)
    (recovery_proved γ hγ h1) hc ht

/-- Conditional on the two analytic inputs at the parameters of the paper. -/
theorem endpoint_of_cuts_trials
    (hc : ∀ (ν : Measure Circle) [ν.IsHaarMeasure], ν.real Set.univ = 2 * Real.pi →
      ∀ (n : ℕ) (γ : ℝ), 2 ≤ n → 0 < γ → γ < 1 → cuts ν n γ)
    (ht : ∀ (ν : Measure Circle) [ν.IsHaarMeasure], ν.real Set.univ = 2 * Real.pi →
      ∀ (n : ℕ) (γ : ℝ), 2 ≤ n → 0 < γ → γ < 1 → trials ν n γ) :
    endpoint :=
  reduceEndpoint absorption_proved transfer_proved recovery_proved hc ht

end Thermal.Stability.Rate
