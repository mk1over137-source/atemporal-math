/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCompactLimit

@[expose] public section

/-!
# The order theorem under the axial criterion
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem sharpOrder_of_axis {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {γ : ℝ}
    (hν : ν.real Set.univ = 2 * π) (hm : 0 < m)
    (hγ : 0 < γ) (hg : γ < 1) (h : reachesAxis ν m γ) : sharpOrder ν (m + 1) γ :=
  sharpOrder_of_reachesSplit hν hm hγ hg (reachesSplit_of_axis hν hm hγ hg h)

theorem endpoint_of_axis
    (h : ∀ (μ : Measure Circle) [μ.IsHaarMeasure], μ.real Set.univ = 2 * π →
      ∀ (k : ℕ) (g : ℝ), 0 < k → 0 < g → g < 1 → reachesAxis μ k g) : endpoint := by
  apply endpoint_of_reachesSplit
  intro μ _ hμ k g hk hg h₁
  exact reachesSplit_of_axis hμ hk hg h₁ (h μ hμ k g hk hg h₁)
end Thermal.Stability.Rate
