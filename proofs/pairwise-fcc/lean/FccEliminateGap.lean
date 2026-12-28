module
public import FccRingList
public import FccNoExceptional

/-! The reverse chart and the two possible types of neighbouring angle rule out
an arc with the exceptional length. -/
@[expose] public section
noncomputable section
open Real
namespace Fcc.Goel.Ring

theorem noExceptional {S : Set E3} (h : Shell S) {v u n : E3} {x : ℝ} (g : Arc S v u n x) :
    x ≠ exceptional :=
  rejectExceptional h (listFour h) (arcKinds h) g

end Fcc.Goel.Ring

