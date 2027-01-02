/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateFrameIdentity

@[expose] public section

/-!
# Invariance of the two restriction errors
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius

theorem cutError_move {ν : Measure Circle} [ν.IsHaarMeasure] (m : ℕ)
    {α a b : ℂ} {S : Set Circle} {u : Circle → ℝ}
    (hα : ‖α‖ < 1) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (hS : MeasurableSet S) (hu : Measurable u) :
    cutError ν m (moveCut hα S) (movedDensity hα u) (pole α a) (pole α b) =
      cutError ν m S u a b := by
  have h₁ := moved_distance ν hα (hu.indicator hS) (poissonP_continuous ha).measurable
  have h₂ := moved_distance ν hα (hu.indicator hS.compl)
    (show Measurable (fun z => m * poissonP b z) from
      measurable_const.mul (poissonP_continuous hb).measurable)
  have hp : movedDensity hα (poissonP a) = poissonP (pole α a) := by
    simpa only [one_mul] using poissonP_move hα ha 1
  rw [hp, move_indicator] at h₁
  rw [poissonP_move hα hb, move_indicator] at h₂
  exact congrArg₂ (· + ·) h₁ h₂
end Thermal.Stability.Rate
