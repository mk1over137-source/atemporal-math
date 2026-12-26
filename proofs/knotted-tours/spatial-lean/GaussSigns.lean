/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import GaussTriangle
import EightTrialsOrder

/-! # The Reidemeister III sign rule on straight projected pieces

Let x, y, z be the horizontal coordinates of the upper, long and lower
crossings of the triangle. The signed displacement from the upper
crossing to the bottom line can be read along either of the two upper
strands. Its sign gives exactly the adjusted-sign relation.
-/

open EightTrials LinkParity

namespace GaussFormula

/-- Sign convention used at the two visits to a directed overcrossing. -/
noncomputable def writhe (e f : Step) : ℤ :=
  stepSign e * (stepSign f * signedOver e.piece f.piece)

/-- A transverse crossing at the specified horizontal coordinate. -/
def MeetsAt (e f : Step) (x : ℝ) : Prop :=
  x ∈ e.piece.overlap f.piece ∧ (e.piece.atX x).y = (f.piece.atX x).y ∧
  (f.piece.atX x).z < (e.piece.atX x).z ∧ e.piece.m ≠ f.piece.m

private theorem correct_direction {α : Type*} [LinearOrder α]
    (p : Track α) (e f : Step) (x y : ℝ)
    (hxy : x ≠ y) (hy : MeetsAt e f y)
    (h : p.a < p.b ↔ if e.right then x < y else y < x) :
    adjusted p (writhe e f) =
      if 0 < (y - x) * (f.piece.m - e.piece.m) then stepSign f else -stepSign f := by
  have ho : e.piece.Over f.piece := ⟨_,hy.1,hy.2.1,hy.2.2.1⟩
  have hm := hy.2.2.2
  simp only [adjusted,writhe,signedOver,ho,ite_true,h]
  have hh : (0 < (y - x) * (f.piece.m - e.piece.m)) ↔
      (x < y ∧ e.piece.m < f.piece.m) ∨ (y < x ∧ f.piece.m < e.piece.m) := by
    rw [mul_pos_iff]
    simp
  rw [show stepSign e = (if e.right then 1 else -1) from rfl]
  grind

variable {α : Type*} [LinearOrder α]

theorem triangle_signs (p q : Track α) (e f g : Step) (x y z : ℝ)
    (hx : MeetsAt e f x) (hy : MeetsAt e g y) (hz : MeetsAt f g z)
    (hxy : x ≠ y) (hxz : x ≠ z)
    (he : p.a < p.b ↔ if e.right then x < y else y < x)
    (hf : q.a < q.b ↔ if f.right then x < z else z < x) :
    adjusted p (writhe e g) = adjusted q (writhe f g) := by
  have h₁ := hx.2.1
  have h₂ := hy.2.1
  have h₃ := hz.2.1
  simp only [Piece.atX] at h₁ h₂ h₃
  have equation : (y - x) * (g.piece.m - e.piece.m) =
      (z - x) * (g.piece.m - f.piece.m) := by linarith
  rw [correct_direction p e g x y hxy hy he,correct_direction q f g x z hxz hz hf,equation]

/-- No separate sign-consistency hypothesis is needed when the three
strands of the triangle are projected spatial segments. -/
theorem move_three_pieces (p q r : Track α) (d : List (Arrow α))
    (e f g : Step) (x y z : ℝ)
    (hx : MeetsAt e f x) (hy : MeetsAt e g y) (hz : MeetsAt f g z)
    (hxy : x ≠ y) (hxz : x ≠ z)
    (he : p.a < p.b ↔ if e.right then x < y else y < x)
    (hf : q.a < q.b ↔ if f.right then x < z else z < x)
    (hpq : Separate p q) (hpr : Separate p r) (hqr : Separate q r)
    (hp : Clear p.a p.b d) (hq : Clear q.a q.b d) (hr : Clear r.a r.b d) :
    let s := writhe e f
    let t := writhe e g
    let u := writhe f g
    value (upper p q s :: long p r t :: lower q r u :: d) =
    value (upper (exchanged p) (exchanged q) s :: long (exchanged p) (exchanged r) t ::
      lower (exchanged q) (exchanged r) u :: d) :=
  move_three p q r _ _ _ d (triangle_signs p q e f g x y z hx hy hz hxy hxz he hf)
    hpq hpr hqr hp hq hr

end GaussFormula
