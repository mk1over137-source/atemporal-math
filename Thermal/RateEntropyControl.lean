/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEntropyEstimate

@[expose] public section

/-!
# Convexity up to the endpoints
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem eulerCorrect_convex (N : ℕ) {γ R : ℝ} (hγ : 0 < γ) (hg : γ < 1) :
    ConvexOn ℝ (Set.Icc 0 R) (eulerCorrect N γ (splitModulus γ R)) := by
  refine convexOn_of_deriv2_nonneg (convex_Icc 0 R)
    (fun x hx => (eulerCorrect_continuous N _ hγ hx.1).continuousWithinAt) ?_ ?_ ?_
  · rw [interior_Icc]
    exact fun x hx => (eulerCorrect_derivative N _ hγ hx.1).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    exact fun x hx => (eulerSecond_derivative N _ hγ hx.1).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    change 0 ≤ deriv (deriv _) x
    rw [(eulerSecond_derivative N (splitModulus γ R) hγ hx.1).deriv]
    exact eulerSecond_nonneg N hγ hg hx.1 hx.2.le
end Thermal.Stability.Rate
