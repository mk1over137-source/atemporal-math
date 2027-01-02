/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateRelativeIdentity

@[expose] public section

/-!
# Equilibria in shifted frames
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius
open scoped ComplexConjugate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {n : ℕ} {γ : ℝ} {a : ℂ}

theorem shifted_zero (hν : ν.real Set.univ = 2 * π) (hn : 0 < n)
    (hγ : 0 < γ) (ha : ‖a‖ < 1) :
    ∃ P : (Fin n → Circle) → ℝ, CircleData ν P (fun z => n * poissonP a z) ∧
      deficit ν γ P (fun z => n * poissonP a z) = 0 := by
  have he : Sharp.ρ n = fun z => n * poissonP 0 z := by
    funext z
    simp [Sharp.ρ, poissonP, K, div_eq_mul_inv]
  have hu : ‖-a‖ < 1 := by rwa [norm_neg]
  have d := (reference_data hν n hγ).move hn γ hu
  rw [equilibrium_zero hν hn hγ, he, poissonP_move hu (by simp : ‖(0 : ℂ)‖ < 1),
    show pole (-a) 0 = a by simp [pole]] at d
  exact ⟨_, d⟩

end Thermal.Stability.Rate
