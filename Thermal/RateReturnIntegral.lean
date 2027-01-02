/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateReturnShift

@[expose] public section

/-!
# Preimages of events under joint shifts
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius

variable {u : ℂ} {n : ℕ} {P : (Fin n → Circle) → ℝ} {E : Set (Fin n → Circle)}

theorem event_pullback (ν : Measure Circle) [ν.IsHaarMeasure] (hu : ‖u‖ < 1)
    (hm : Measurable P) (hE : MeasurableSet E) :
    (∫ x in shifts hu ⁻¹' E, P x ∂configBase ν n) =
      ∫ y in E, movedJoint hu P y ∂configBase ν n := by
  have hs := hE.preimage (shifts_continuous hu).measurable
  rw [← integral_indicator hs, ← integral_indicator hE,
    (configuration ν hu).integral ((measurable_movedJoint hu hm).indicator hE)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : shifts hu x ∈ E
  · rw [Set.indicator_of_mem (show x ∈ shifts hu ⁻¹' E from hx),
      Set.indicator_of_mem hx, pull_joint]
  rw [Set.indicator_of_notMem (show x ∉ shifts hu ⁻¹' E from hx),
    Set.indicator_of_notMem hx, mul_zero]

theorem retained_move (hu : ‖u‖ < 1) (p : ℝ) (E : Set (Fin n → Circle))
    (P : (Fin n → Circle) → ℝ) :
    movedJoint hu (retained p (shifts hu ⁻¹' E) P) = retained p E (movedJoint hu P) := by
  by_cases hp : p = 0
  · simp [retained, hp]
  have hv : ‖-u‖ < 1 := by rwa [norm_neg]
  funext y
  let x := shifts hv y
  have hy : shifts hu x = y := by
    funext i
    change shift hu (shift hv (y i)) = y i
    simpa using shift_left hv (y i)
  have he : x ∈ shifts hu ⁻¹' E ↔ y ∈ E := by rw [Set.mem_preimage, hy]
  simp only [retained, ite_eq_right hp]
  change ((1 - p)⁻¹ * (shifts hu ⁻¹' E)ᶜ.indicator P x) / jac u x = _
  by_cases hy' : y ∈ E
  · simp [he, hy']
  rw [Set.indicator_of_mem (show x ∈ (shifts hu ⁻¹' E)ᶜ from mt he.mp hy'),
    Set.indicator_of_mem (show y ∈ Eᶜ from hy'), mul_div_assoc]
  rfl
end Thermal.Stability.Rate
