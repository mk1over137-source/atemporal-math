/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateFrameMap

@[expose] public section

/-!
# Transporting a fitted cut through one disk shift
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius

variable {m : ℕ} {ν : Measure Circle} [ν.IsHaarMeasure] {a b α : ℂ} {B : ℝ}
    {P : (Fin (m + 1) → Circle) → ℝ}

theorem diskSplit.move (h : diskSplit ν P a b B)
    (hP : Measurable P) (hα : ‖α‖ < 1) :
    diskSplit ν (movedJoint hα P) (pole α a) (pole α b) B := by
  obtain ⟨ha, hb, S, q, u, hS, he, hq, hr, du, h⟩ := h
  have ht := measurable_moveCut hα hS
  have hm := event_pullback ν hα hP (measurable_badCount (m + 1) ht)
  rw [pull_badCount] at hm
  have dv := (du.move (Nat.succ_pos m) 0 hα).1
  have hk := retained_move hα q (badCount (m + 1) (moveCut hα S)) P
  rw [pull_badCount] at hk
  rw [hk] at dv
  refine ⟨pole_inside hα ha, pole_inside hα hb, _, q, _, ht, hm.symm.trans he, hq, hr, dv, ?_⟩
  rwa [cutError_move m hα ha hb hS du.hρ]
end Thermal.Stability.Rate
