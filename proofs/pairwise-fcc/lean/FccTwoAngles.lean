module
public import FccEliminateGap
public import FccOrdinaryAngles

/-! Specialize the comparison at a largest realized ordinary gap. -/
@[expose] public section
noncomputable section
open Real
namespace Fcc.Goel.Ring

theorem twoValues {S : Set E3} (h : Shell S) {v u n : E3} {x : ℝ} (g : Arc S v u n x) :
    x = alpha ∨ x = ordinary :=
  regularAngles h (listFour h) (arcKinds h) (noExceptional h) oppositeArc g

end Fcc.Goel.Ring

