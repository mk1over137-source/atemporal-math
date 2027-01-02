/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateFactor

@[expose] public section

/-!
# Power interpolation of the Gibbs weight

All terms except the cost and the tilt scale exactly with the exponent.
The identity is pointwise, even at collisions or a zero of the tilt.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {n : ℕ}

theorem weight_power (ν : Measure Circle) (γ : ℝ) (σ s : Circle → ℝ)
    (x : Fin n → Circle) :
    weight ν γ σ s x = costFactor n γ * (weight ν 1 σ (fun _ => 1) x) ^ γ *
      ∏ i, s (x i) ^ (1 - γ) := by
  have h := chordProduct_nonneg x
  have hp : 0 ≤ ∏ i, exp (2 * circlePotential ν σ (x i)) :=
    Finset.prod_nonneg (fun _ _ => (exp_pos _).le)
  simp only [weight, one_mul, mul_one, one_rpow]
  rw [potential_product (fun i => circlePotential ν σ (x i)) (fun i => s (x i)),
    mul_rpow (mul_nonneg (exp_pos _).le (rpow_nonneg h _)) hp,
    mul_rpow (exp_pos _).le (rpow_nonneg h _), rpow_mul h, ← exp_mul, costFactor]
  have he : exp (-dysonCost n γ - γ * pairing ν σ σ) =
      exp (γ * dysonCost n 1 - dysonCost n γ) *
        exp ((-dysonCost n 1 - pairing ν σ σ) * γ) := by
    rw [← exp_add]
    ring_nf
  rw [he]
  ring

end Thermal.Stability.Rate
