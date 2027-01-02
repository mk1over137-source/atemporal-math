/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateFrameData

@[expose] public section

/-!
# The cut and the retained count under a common shift
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius

variable {α : ℂ} {S : Set Circle}

/-- The image of the cut, expressed by the inverse shift. -/
def moveCut (hα : ‖α‖ < 1) (S : Set Circle) :=
  shift (a := -α) (by rwa [norm_neg]) ⁻¹' S

theorem measurable_moveCut (hα : ‖α‖ < 1) (hS : MeasurableSet S) :
    MeasurableSet (moveCut hα S) :=
  hS.preimage (shift_continuous (a := -α) (by rwa [norm_neg])).measurable

theorem pull_badCount (n : ℕ) (hα : ‖α‖ < 1) (S : Set Circle) :
    shifts hα ⁻¹' badCount n (moveCut hα S) = badCount n S := by
  ext x
  simp only [Set.mem_preimage, badCount_iff, moveCut, shifts, Function.comp_apply, shift_left hα _]

theorem move_indicator (hα : ‖α‖ < 1) (S : Set Circle) (u : Circle → ℝ) :
    movedDensity hα (S.indicator u) = (moveCut hα S).indicator (movedDensity hα u) := by
  funext z
  have hi : ‖-α‖ < 1 := by rwa [norm_neg]
  by_cases hz : shift hi z ∈ S
  · rw [Set.indicator_of_mem (show z ∈ moveCut hα S from hz)]
    simp only [movedDensity, Set.indicator_of_mem hz]
  rw [Set.indicator_of_notMem (show z ∉ moveCut hα S from hz)]
  simp only [movedDensity, Set.indicator_of_notMem hz, zero_div]
end Thermal.Stability.Rate
