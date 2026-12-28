module

public import FccCapData

public section

namespace Kissing3D

private theorem capCoordinate {c : ℝ} (ha : 59/100 ≤ c) (hb : c ≤ 1) :
    ∃ x : ℝ, c = (41*x + 59)/100 ∧ 0 ≤ x ∧ x ≤ 1 ∧ musinF (-c) ≤ capP x := by
  refine ⟨(100*c - 59)/41, by ring, by linarith only [ha], by linarith only [hb], ?_⟩
  unfold capP
  rw [show (41*((100*c - 59)/41) + 59)/100 = c by ring]
  exact musinF_le_maj2 ha hb

/-- A three-point cap gains a nonnegative fourth term at the lower endpoint. -/
theorem capThree (hb : capBudget) : MusinH3 := by
  intro a b c ha ha' hb₁ hb' hc hc' hq
  obtain ⟨x, rfl, hx, hx', ux⟩ := capCoordinate ha ha'
  obtain ⟨y, rfl, hy, hy', uy⟩ := capCoordinate hb₁ hb'
  obtain ⟨z, rfl, hz, hz', uz⟩ := capCoordinate hc hc'
  have H : capCondition (x+y+z+0) (x^2+y^2+z^2+0^2) := by
    unfold capCondition
    linarith only [hq]
  have h := hb x y z 0 hx hx' hy hy' hz hz' le_rfl zero_le_one H
  have h0 : 0 ≤ capP 0 := by norm_num [capP, musinMaj2]
  linarith only [h, h0, ux, uy, uz, musinF_one]

/-- The affine change of coordinates rescales both sides of the constraint by (41/100)². -/
theorem capFour (hb : capBudget) : MusinH4 := by
  intro a b c d ha ha' hb₁ hb' hc hc' hd hd' hq
  obtain ⟨x, rfl, hx, hx', ux⟩ := capCoordinate ha ha'
  obtain ⟨y, rfl, hy, hy', uy⟩ := capCoordinate hb₁ hb'
  obtain ⟨z, rfl, hz, hz', uz⟩ := capCoordinate hc hc'
  obtain ⟨w, rfl, hw, hw', uw⟩ := capCoordinate hd hd'
  have H : capCondition (x+y+z+w) (x^2+y^2+z^2+w^2) := by
    unfold capCondition
    linarith only [hq]
  have h := hb x y z w hx hx' hy hy' hz hz' hw hw' H
  linarith only [h, ux, uy, uz, uw, musinF_one]

end Kissing3D
