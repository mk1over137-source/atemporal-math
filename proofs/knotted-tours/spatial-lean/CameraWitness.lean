/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import CameraCollision
import CameraDet
import CameraPoly

/-! # A direction witnessing nonconcurrence of three disjoint lines -/

open PlaneNull LinkParity
namespace TourObservable
noncomputable section

/-- The shear sending a direction with nonzero depth to the depth axis. -/
def along (d : Point) : Parameters := ![0, -d 0 / d 2, -d 1 / d 2]

/-- Action of the three shear parameters on one spatial point. -/
def onPoint (t : Parameters) (p : Point) : Point := (Frame.mk (t 0) (t 1) (t 2)).apply p

private theorem area_along {d : Point} (h : d 2 ≠ 0) (a b c : Point) :
    sideArea (onPoint (along d) a) (onPoint (along d) b) (onPoint (along d) c) =
      det3 (b - a) (c - a) d / d 2 := by
  simp [sideArea,onPoint,along,Frame.apply,det3]
  field_simp
  ring

private theorem repeat_det (a b : Point) : det3 a b b = 0 := by
  unfold det3
  ring

private theorem difference_det (a b c d : Point) :
    det3 (b-a) (c-a) (c-d) = -det3 (b-a) (c-a) (d-a) := by
  simp [det3]
  ring

/-- The three lines are AB, CD and EF. A view along CA sends A to C.
The projected line EF misses that point, and B does not lie on CD. -/
theorem triple_nonzero {a b c d e f : Point} (h : (a-c) 2 ≠ 0)
    (h₁ : det3 (d-c) (b-c) (a-c) ≠ 0) (h₂ : det3 (f-e) (a-e) (c-e) ≠ 0) :
    ∃ t, let z := onPoint t
      tripleTest (z a) (z b) (z c) (z d) (z e) (z f) ≠ 0 := by
  refine ⟨along (a-c),?_⟩
  dsimp only [tripleTest]
  rw [area_along h c d a, repeat_det, zero_div, zero_mul, zero_sub, neg_ne_zero,
    area_along h c d b, area_along h e f a, difference_det e f a c]
  exact mul_ne_zero (div_ne_zero h₁ h) (div_ne_zero (neg_ne_zero.mpr h₂) h)

end
end TourObservable
