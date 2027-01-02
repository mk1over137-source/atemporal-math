/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEventScalar

@[expose] public section

/-!
# What remains to fit after selection
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

/-- The two group laws at the chosen cut, before fitting their individual centres. -/
def projected {m : ℕ} (ν : Measure Circle) (γ ε C d : ℝ)
    (ρ : Circle → ℝ) (I : Set Circle) (Q : (Fin (m + 1) → Circle) → ℝ) : Prop :=
  ∃ (u : Circle → ℝ) (f : (Fin 1 → Circle) → ℝ) (g : (Fin m → Circle) → ℝ),
    CircleData ν Q u ∧ CircleData ν f (I.indicator u) ∧ CircleData ν g (Iᶜ.indicator u) ∧
    (∫ z, |I.indicator u z - poissonP (-south d) z| ∂ν) ≤ 1 / 4 ∧
    (∫ z, |Iᶜ.indicator u z - m * poissonP (south d) z| ∂ν) ≤ 1 / 4 ∧
    deficit ν γ f (I.indicator u) + deficit ν γ g (Iᶜ.indicator u) < ε ∧
    threshold (m + 1) γ + (deficit ν γ f (I.indicator u) + deficit ν γ g (Iᶜ.indicator u)) ≤
      deficit ν γ Q u + C * axisMoment ν ρ

/-- A coefficient depending only on the parameters. -/
def axisCharge (m : ℕ) (γ : ℝ) := 2 * γ * (128 * (m + 1 : ℝ))

theorem axisCharge_pos (m : ℕ) {γ : ℝ} (hγ : 0 < γ) : 0 < axisCharge m γ := by
  unfold axisCharge
  positivity
end Thermal.Stability.Rate
