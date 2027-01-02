/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.EqualDiskDefs

@[expose] public section

/-!
# The admissible Poisson profiles
-/

open MeasureTheory MvPolynomial Filter
open scoped ComplexConjugate Topology

noncomputable section

namespace Thermal

variable {n : ℕ}

/-- Summed marginal of an extremizer. In this convention the disk parameters
are conjugates of the poles. A common pole is required below the transition. -/
def Profiles (ν : Measure Circle) (n : ℕ) (γ : ℝ) (ρ : Circle → ℝ) : Prop :=
  ∃ a : Fin n → ℂ, (∀ i, ‖a i‖ < 1) ∧ (γ < 1 → ∀ i j, a i = a j) ∧
    ρ =ᵐ[ν] fun z => (∑ i, Mobius.K (a i) z) / (2 * Real.pi)

end Thermal
