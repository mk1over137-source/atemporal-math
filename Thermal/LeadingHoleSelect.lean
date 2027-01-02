/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingHoleFit

@[expose] public section

/-!
# Simultaneous choices of the two ordered conditional laws
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Hole


variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ}
  {δ : ℝ} {γ : ℕ → ℝ} {Q : ℕ → (Fin (m + 1) → Circle) → ℝ} {u : ℕ → Circle → ℝ}

theorem select_groups (hm : 0 < m) (hδ : δ < 1 / 2) (hγ : ∀ᶠ j in atTop, 0 ≤ γ j)
    (hd : ∀ᶠ j in atTop, CircleData ν (Q j) (u j))
    (hs : ∀ᶠ j in atTop, ∀ᵐ y ∂configBase ν (m + 1), Q j y ≠ 0 → y ∈ ⋃ i, narrowCap δ i) :
    ∃ (f : ℕ → (Fin 1 → Circle) → ℝ) (k : ℕ → (Fin m → Circle) → ℝ),
      ∀ᶠ j in atTop,
        CircleData ν (f j) ((northCap δ).indicator (u j)) ∧
        CircleData ν (k j) ((northCap δ)ᶜ.indicator (u j)) ∧
        threshold (m + 1) (γ j) + deficit ν (γ j) (f j) ((northCap δ).indicator (u j)) +
          deficit ν (γ j) (k j) ((northCap δ)ᶜ.indicator (u j)) -
          2 * γ j * restrictedCost (law ν (u j)) (northCap δ) ≤ deficit ν (γ j) (Q j) (u j) := by
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hγ.and (hd.and hs))
  have he (j : ℕ) (hj : J ≤ j) :=
    groups hm hδ (hJ j hj).1 (hJ j hj).2.1 (hJ j hj).2.2
  choose! f k h using he
  exact ⟨f, k, eventually_atTop.mpr ⟨J, h⟩⟩

end Thermal.Stability.Rate.Leading.Hole
