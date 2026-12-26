/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import CameraWitness
import Mathlib.Topology.Baire.CompleteMetrizable

/-! # Simultaneous avoidance of triple intersections -/

open PlaneNull LinkParity
namespace TourObservable
noncomputable section

private theorem side_poly (a b c : Point) :
    PolynomialView (fun t => sideArea (onPoint t a) (onPoint t b) (onPoint t c)) := by
  simp [sideArea,onPoint,Frame.apply]
  repeat' first | apply PolynomialView.sub | apply PolynomialView.add | apply PolynomialView.mul |
    apply PolynomialView.coord | apply PolynomialView.const

variable {n : ℕ} {x : Fin n → Point} {i j k l p q : Fin n}

/-- Parameter choices avoiding the specified incidence of three lines. -/
def goodTriple (x : Fin n → Point) (i j k l p q : Fin n) : Set Parameters :=
  {t | tripleTest (view t x i) (view t x j) (view t x k)
    (view t x l) (view t x p) (view t x q) ≠ 0}

theorem triple_open : IsOpen (goodTriple x i j k l p q) := by
  apply isOpen_ne_fun _ continuous_const
  simp [tripleTest,sideArea,view,Frame.apply]
  fun_prop

theorem triple_dense (hg : GeneralPosition x) (hz : Function.Injective fun i => x i 2)
    (h : [i,j,k,l,p,q].Nodup) : Dense (goodTriple x i j k l p q) := by
  have h₁ : [k,l,j,i].Nodup := by simp at h ⊢; grind
  have h₂ : [p,q,i,k].Nodup := by simp at h ⊢; grind
  have hn : (x i - x k) 2 ≠ 0 := sub_ne_zero.mpr (hz.ne (by simp at h; grind))
  refine dense_poly ?_ (triple_nonzero hn (det3_ne hg h₁) (det3_ne hg h₂))
  exact ((side_poly (x k) (x l) (x i)).mul (side_poly (x p) (x q) (x j))).sub
    ((side_poly (x k) (x l) (x j)).mul (side_poly (x p) (x q) (x i)))

end
end TourObservable
