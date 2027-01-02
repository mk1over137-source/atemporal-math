/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.AllTemperatures

@[expose] public section

/-!
# Stability in a fixed circular frame

The entropy of the summed marginal has mass n. Both reference measures
are normalised with respect to Haar measure of total mass 2π.
-/

open MeasureTheory Real

noncomputable section

namespace Thermal.Stability

section

attribute [local instance high] Thermal.two_at_least_two

/-- Relative entropy of the joint law against the circular ensemble, expanded
on the finite branch. -/
def joint {n : ℕ} (ν : Measure Circle) (γ : ℝ) (P : (Fin n → Circle) → ℝ) : ℝ :=
  let μ := Measure.pi (fun _ : Fin n => ν)
  2 * γ * (∫ x, P x * pairSum x ∂μ) + (∫ x, P x * log (P x) ∂μ) +
    angleCost n γ + (1 - γ) * n * log (2 * π)

end

/-- Entropy of the summed marginal relative to the uniform density of mass n. -/
def marginal (ν : Measure Circle) (n : ℕ) (ρ : Circle → ℝ) : ℝ :=
  (∫ y, ρ y * log (ρ y) ∂ν) - n * log ((n : ℝ) / (2 * π))

section

attribute [local instance high] Thermal.two_at_least_two

/-- The difference of the right and left sides of the sharp thermal estimate. -/
def deficit {n : ℕ} (ν : Measure Circle) (γ : ℝ) (P : (Fin n → Circle) → ℝ)
    (ρ : Circle → ℝ) : ℝ :=
  let μ := Measure.pi (fun _ : Fin n => ν)
  2 * γ * (∫ x, P x * pairSum x ∂μ) + (∫ x, P x * log (P x) ∂μ) -
    (γ * (∫ y, ρ y * circlePotential ν ρ y ∂ν) +
     (1 - γ) * (∫ y, ρ y * log (ρ y) ∂ν) - dysonCost n γ)

end

theorem deficit_eq {n : ℕ} (ν : Measure Circle) (γ : ℝ) (hn : 0 < n)
    (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ) :
    deficit ν γ P ρ = joint ν γ P - (1 - γ) * marginal ν n ρ -
      γ * (∫ y, ρ y * circlePotential ν ρ y ∂ν) := by
  unfold deficit joint marginal dysonCost
  rw [log_div (by positivity) (by positivity)]
  ring

end Thermal.Stability
