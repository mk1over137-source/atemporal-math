/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSequenceMain

@[expose] public section

/-!
# Finite chains of common shifts of two poles
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

/-- One shift with the same interior parameter on both coordinates. -/
def commonShift (x y : ℂ × ℂ) : Prop :=
  ∃ u : ℂ, ‖u‖ < 1 ∧ y = (pole u x.1, pole u x.2)

/-- Reachability of an ordered pair by a finite sequence of common shifts. -/
def viaShifts (a b c d : ℂ) : Prop :=
  Relation.ReflTransGen commonShift (a, b) (c, d)

theorem viaShifts.step (a b : ℂ) {u : ℂ} (hu : ‖u‖ < 1) :
    viaShifts a b (pole u a) (pole u b) :=
  Relation.ReflTransGen.single ⟨u, hu, rfl⟩

theorem viaShifts.trans {a b c d e f : ℂ} (h : viaShifts a b c d) (k : viaShifts c d e f) :
    viaShifts a b e f :=
  Relation.ReflTransGen.trans h k
end Thermal.Stability.Rate
