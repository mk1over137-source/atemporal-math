/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateDefectEstimate

@[expose] public section

/-!
# A second moment independent of the cut

Use the smaller squared distance to estimate the mass of any region
away from both endpoints. A cut may then be chosen using the full law.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

/-- Squared distance to the nearer of the two marked points. -/
def axisCost (z : Circle) := min (dist z 1 ^ 2) (dist z (-1) ^ 2)

/-- Total cost of the unlabelled profile. -/
def axisMoment (ν : Measure Circle) (ρ : Circle → ℝ) := ∫ z, axisCost z * ρ z ∂ν

theorem axisCost_continuous : Continuous axisCost := by
  unfold axisCost
  fun_prop

theorem axisCost_nonneg (z : Circle) : 0 ≤ axisCost z :=
  le_min (sq_nonneg _) (sq_nonneg _)

theorem axisCost_le (z : Circle) : axisCost z ≤ 4 := by
  have h := chordSq_le_one z 1
  unfold chordSq at h
  exact (min_le_left _ _).trans (by linarith)

variable {ν : Measure Circle} {ρ : Circle → ℝ}

theorem axisCost_int (h : Integrable ρ ν) :
    Integrable (fun z => axisCost z * ρ z) ν :=
  compact_mul_int axisCost_continuous h

theorem axisMoment_nonneg (d : Profile ν ρ) : 0 ≤ axisMoment ν ρ :=
  integral_nonneg fun z => mul_nonneg (axisCost_nonneg z) (d.nn z)
end Thermal.Stability.Rate
