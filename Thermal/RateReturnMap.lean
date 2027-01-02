/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateReturnModel

@[expose] public section

/-!
# Returning a fitted pair through a disk shift
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ}
    {P : (Fin (m + 1) → Circle) → ℝ} {u : ℂ}

theorem shift_fit_back (hu : ‖u‖ < 1) {E : Set (Fin (m + 1) → Circle)}
    {p H : ℝ} {a b : ℂ} {w : Circle → ℝ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (d : CircleData ν (retained p E (movedJoint hu P)) w) (h : pairFit ν m w a b H) :
    ∃ v, CircleData ν (retained p (shifts hu ⁻¹' E) P) v ∧
      pairFit ν m v (pole (-u) a) (pole (-u) b) H := by
  have hv : ‖-u‖ < 1 := by rwa [norm_neg]
  have dv := (d.move (Nat.succ_pos m) 0 hv).1
  rw [← retained_move, inverse_joint] at dv
  exact ⟨_, dv, h.move ha hb hv⟩

theorem returnsFits.shift (hu : ‖u‖ < 1) (hm : Measurable P) :
    returnsFits ν P (movedJoint hu P) := by
  have hv : ‖-u‖ < 1 := by rwa [norm_neg]
  intro E hE
  refine ⟨_, hE.preimage (shifts_continuous hu).measurable,
    event_pullback ν hu hm hE, ?_⟩
  intro p H a b w ha hb d fit
  obtain ⟨v, dv, g⟩ := shift_fit_back hu ha hb d fit
  exact ⟨_, _, v, pole_inside hv ha, pole_inside hv hb, separation_shift hv ha hb, dv, g⟩
end Thermal.Stability.Rate
