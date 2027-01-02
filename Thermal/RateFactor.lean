/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEnsembleBound

@[expose] public section

/-!
# Real powers across the reference product

Multiplicativity needs only nonnegativity. This also handles exponent zero
with the convention used for real powers in the definitions.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {n : ℕ}

theorem prod_power {ι : Type*} (I : Finset ι) {f : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) (γ : ℝ) :
    (∏ i ∈ I, f i) ^ γ = ∏ i ∈ I, f i ^ γ := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      mul_rpow (hf _) (Finset.prod_nonneg fun j _ => hf j), ih]

/-- Change of the finite normalization on taking a real power. -/
def costFactor (n : ℕ) (γ : ℝ) : ℝ := exp (γ * dysonCost n 1 - dysonCost n γ)

theorem costFactor_pos (n : ℕ) (γ : ℝ) : 0 < costFactor n γ :=
  exp_pos _

theorem potential_product (u s : Fin n → ℝ) (γ : ℝ) :
    (∏ i, exp (2 * γ * u i) * s i ^ (1 - γ)) =
      (∏ i, exp (2 * u i)) ^ γ * ∏ i, s i ^ (1 - γ) := by
  rw [Finset.prod_mul_distrib, prod_power _ (fun i => (exp_pos (2 * u i)).le)]
  refine congrArg (· * ∏ i, s i ^ (1 - γ)) (Finset.prod_congr rfl ?_)
  intro i _
  rw [← exp_mul]
  ring_nf

end Thermal.Stability.Rate
