module

public import FccCapHeavy
public import FccCapHigh

public section

namespace Kissing3D

private theorem capCentral {x y z w : ℝ} (hx : 0 ≤ x) (hX : x ≤ 1)
    (hy : 0 ≤ y) (hY : y ≤ 1) (hz : 0 ≤ z) (hZ : z ≤ 1) (hw : 0 ≤ w) (hW : w ≤ 1)
    (hs : 1 ≤ x+y+z+w) (ha : x+y+z+w ≤ 134/100)
    (hq : x^2+y^2+z^2+w^2 ≤ 1 - 27/100*(x+y+z+w-1)) :
    capP x + capP y + capP z + capP w ≤ 2889/1000 := by
  rcases le_total (68/100) x with mx | mx
  · exact capHeavy mx hX hy hz hw hs ha hq
  rcases le_total (68/100) y with my | my
  · have h := capHeavy my hY hx hz hw (by linarith only [hs])
      (by linarith only [ha]) (by linarith only [hq])
    linarith only [h]
  rcases le_total (68/100) z with mz | mz
  · have h := capHeavy mz hZ hx hy hw (by linarith only [hs])
      (by linarith only [ha]) (by linarith only [hq])
    linarith only [h]
  rcases le_total (68/100) w with mw | mw
  · have h := capHeavy mw hW hx hy hz (by linarith only [hs])
      (by linarith only [ha]) (by linarith only [hq])
    linarith only [h]
  linarith only [ha, capShort hx mx, capShort hy my, capShort hz mz, capShort hw mw]

theorem capBudgetProof : capBudget := by
  intro x y z w hx hX hy hY hz hZ hw hW hg
  rcases le_total (x+y+z+w) 1 with hs | hs
  · linarith only [hs, capLow hx hX, capLow hy hY, capLow hz hZ, capLow hw hW]
  rcases le_total (x+y+z+w) (134/100) with ha | ha
  · exact capCentral hx hX hy hY hz hZ hw hW hs ha (capFirst hs ha hg)
  apply capHigh ha _ hg
  · linarith only [capMid hx hX, capMid hy hY, capMid hz hZ, capMid hw hW]
  · linarith only [capTop hx hX, capTop hy hY, capTop hz hZ, capTop hw hW]
  · linarith only [sq_nonneg (x-y), sq_nonneg (x-z), sq_nonneg (x-w),
      sq_nonneg (y-z), sq_nonneg (y-w), sq_nonneg (z-w)]

end Kissing3D
