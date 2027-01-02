/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCutTransfer

@[expose] public section

/-!
# Cost of the selected cut for every good conditional intensity

The cut depends on the original profile. The retained mass may
be one and no exceptional conditional is then needed.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Set

/-- Interaction of the restrictions of a measure to the two sides. -/
def restrictedCost (μ : Measure Circle) (I : Set Circle) : ℝ :=
  ∫ z, crossLog z.1 z.2 ∂(μ.restrict I).prod (μ.restrict Iᶜ)

/-- A common cut works for every intensity scaled by a retention
factor of at least one half to lie below the full profile. -/
theorem select_axis_cost {ν : Measure Circle} {ρ : Circle → ℝ} (dr : Profile ν ρ) :
    ∃ t : ℝ, 3 / 4 ≤ t ∧ t ≤ 5 / 4 ∧
      ∀ (u : Circle → ℝ) (p : ℝ), p ≤ 1 / 2 → (∀ᵐ z ∂ν, (1 - p) * u z ≤ ρ z) →
        restrictedCost (law ν u) (Metric.ball (1 : Circle) t) ≤
          128 * (∫ z, ρ z ∂ν) * axisMoment ν ρ := by
  obtain ⟨t, ht, ht', -, h⟩ := axis_selection dr (fun _ => True) (ae_of_all _ fun _ => trivial)
  refine ⟨t, ht, ht', ?_⟩
  intro u p hp hu
  have hm := conditional_measure dr hp hu
  apply h
  · rw [← Measure.restrict_smul]
    exact Measure.restrict_mono (Set.Subset.refl _) hm
  · rw [← Measure.restrict_smul]
    exact Measure.restrict_mono (Set.Subset.refl _) hm
end Thermal.Stability.Rate
