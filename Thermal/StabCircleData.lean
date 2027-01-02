/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Assisted by OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.StabDefs

@[expose] public section

/-!
# Finite data for stability on the circle

The fields are the density, marginal and integrability hypotheses of
`Thermal.circle_dual_data`. The measure and the particle count are parameters.
-/

open MeasureTheory Real

namespace Thermal.Stability

/-- The admissible class with finite entropy and finite pair interaction. -/
structure CircleData {n : ℕ} (ν : Measure Circle)
    (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ) : Prop where
  hρ : Measurable ρ
  h0 : ∀ x, 0 ≤ ρ x
  hP : Measurable P
  hp : ∀ x, 0 ≤ P x
  hm : HasSummedMarginal (Measure.pi fun _ : Fin n => ν) ν P ρ
  h1 : ∫ x, P x ∂Measure.pi (fun _ : Fin n => ν) = 1
  hE : Integrable (fun x => P x * log (P x)) (Measure.pi fun _ : Fin n => ν)
  hH : Integrable (fun x => P x * pairSum x) (Measure.pi fun _ : Fin n => ν)
  hS : Integrable (fun y => ρ y * log (ρ y)) ν

end Thermal.Stability
