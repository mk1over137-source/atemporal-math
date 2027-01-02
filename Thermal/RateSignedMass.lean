/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSignedControl

@[expose] public section

/-!
# Domination transports an upper moment bound
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} {ρ v : Circle → ℝ} {p : ℝ}

theorem axisMoment_domination (hi : Integrable ρ ν) (hv : Integrable v ν)
    (he : ∀ z, p * v z ≤ ρ z) : p * axisMoment ν v ≤ axisMoment ν ρ := by
  unfold axisMoment
  rw [← integral_const_mul]
  refine integral_mono ((axisCost_int hv).const_mul p) (axisCost_int hi) ?_
  intro z
  change p * (axisCost z * v z) ≤ axisCost z * ρ z
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (he z) (axisCost_nonneg z)
end Thermal.Stability.Rate
