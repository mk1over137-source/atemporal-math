/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof.
-/
import AmbientMotion
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Expanding one side of a spherical triangle to two

Use coordinates ((x,y),(z,w)). The displacement along (-1,-1,1,0)
depends only on x+z and y+z, so the inverse is the opposite translation.
In the chart the base is the first quadrant and the other two sides
are the quarter circles in the xz and yz planes.
-/
namespace PetalAmbient
noncomputable section

private def size (v : Space) : ℝ := max 0 (min (v.1.1 + v.2.1) (v.1.2 + v.2.1))

private def shift (t : ℝ) (v : Space) : Space :=
  ((v.1.1 - t * size v, v.1.2 - t * size v), (v.2.1 + t * size v, v.2.2))

private theorem cancel_shift (t : ℝ) (v : Space) : shift (-t) (shift t v) = v := by
  have h : size (shift t v) = size v := by
    unfold size shift
    dsimp
    rw [sub_add_add_cancel,sub_add_add_cancel]
  unfold shift at h ⊢
  simp only [h, neg_mul]
  ext <;> dsimp <;> ring

private def expansion : Motion where
  map t :=
    { toFun := shift t
      invFun := shift (-t.val)
      left_inv := cancel_shift _
      right_inv := fun v => by simpa only [neg_neg] using cancel_shift (-t.val) v
      continuous_toFun := by unfold shift size; fun_prop
      continuous_invFun := by unfold shift size; fun_prop }
  cont := by change Continuous (fun z : unitInterval × Space => shift z.1 z.2)
             unfold shift size
             fun_prop
  invCont := by change Continuous (fun z : unitInterval × Space => shift (-z.1.val) z.2)
                unfold shift size
                fun_prop
  start v := by change shift (0 : unitInterval) v = v; simp [shift]
  hom t r hr v := by
    change shift t (r • v) = r • shift t v
    have h : size (r • v) = r * size v := by
      simp [size,mul_max_of_nonneg _ _ hr,mul_min_of_nonneg _ _ hr,mul_add]
    simp only [shift,h,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ext <;> dsimp <;> ring

/-- Cones over the three sides of the coordinate triangle. -/
def xy : Set Space :=
  {v | ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ v = ((x,y),(0,0))}

/-- The side from the first base endpoint to the apex. -/
def xz : Set Space :=
  {v | ∃ x z : ℝ, 0 ≤ x ∧ 0 ≤ z ∧ v = ((x,0),(z,0))}

/-- The side from the second base endpoint to the apex. -/
def yz : Set Space :=
  {v | ∃ y z : ℝ, 0 ≤ y ∧ 0 ≤ z ∧ v = ((0,y),(z,0))}

private theorem endpoint (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    expansion.map 1 ((x,y),(0,0)) = ((x-min x y,y-min x y),(min x y,0)) := by
  change shift (1 : unitInterval) _ = _
  simp [shift, size, max_eq_right (le_min hx hy)]

private theorem image_base : expansion.map 1 '' xy = xz ∪ yz := by
  ext v
  constructor
  · rintro ⟨_,⟨x,y,hx,hy,rfl⟩,rfl⟩
    rw [endpoint x y hx hy]
    rcases le_total x y with h|h
    · rw [min_eq_left h,sub_self]
      exact .inr ⟨_,_,sub_nonneg.mpr h,hx,rfl⟩
    · rw [min_eq_right h,sub_self]
      exact .inl ⟨_,_,sub_nonneg.mpr h,hy,rfl⟩
  · rintro (⟨x,z,hx,hz,rfl⟩|⟨y,z,hy,hz,rfl⟩)
    · have h := add_nonneg hx hz
      refine ⟨_,⟨x+z,z,h,hz,rfl⟩,?_⟩
      rw [endpoint _ _ h hz,min_eq_right (le_add_of_nonneg_left hx),add_sub_cancel_right,sub_self]
    · have h := add_nonneg hy hz
      refine ⟨_,⟨z,y+z,hz,h,rfl⟩,?_⟩
      rw [endpoint _ _ hz h,min_eq_left (le_add_of_nonneg_left hy),add_sub_cancel_right,sub_self]

/-- Expand the triangle while the other edges stay fixed. -/
theorem expand {R : Set Space}
    (free : ∀ v ∈ R, v.1.1 + v.2.1 ≤ 0 ∨ v.1.2 + v.2.1 ≤ 0) :
    Moves (xy ∪ R) ((xz ∪ yz) ∪ R) := by
  refine ⟨expansion, ?_⟩
  rw [Set.image_union, image_base, Set.EqOn.image_eq_self]
  intro v hv
  have hs : size v = 0 := max_eq_left (min_le_iff.mpr (free _ hv))
  change shift (1 : unitInterval) v = v
  simp [shift,hs]

end
end PetalAmbient
