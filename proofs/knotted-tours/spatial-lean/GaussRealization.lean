/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import GaussConway
import GaussMotion
import Mathlib.Tactic.Ring

/-! # Consistency and exact scope of the second-order polynomial interface

The interface asks for the existence of a one-component diagram in the
mixed relation. It leaves the choice of smoothing open. This allows
a degree-two realization on all arrow lists. The same interface determines
the second coefficient uniquely on the entire admitted domain.
-/

namespace GaussFormula
open Polynomial
open scoped Classical
noncomputable section
variable {α : Type*} [LinearOrder α]

/-- The normalized quadratic polynomial of a based arrow diagram. -/
def quadratic (d : List (Arrow α)) : ℤ[X] := 1 + C (value d) * X^2

/-- The linear contribution of a two-component smoothing. -/
def linearPart (x : Arrow α) (d : List (Arrow α)) : ℤ[X] := C (smoothing x d) * X

theorem quadratic_coeff (d : List (Arrow α)) : (quadratic d).coeff 2 = value d := by
  rw [quadratic,coeff_add,coeff_one,ite_eq_right (by decide),zero_add,coeff_C_mul_X_pow]
  simp

theorem quadratic_invariant {d e : List (Arrow α)} (h : Related d e) :
    quadratic d = quadratic e := by
  rw [quadratic,quadratic,invariant h]

private theorem quadratic_skein (a b : List (Arrow α)) (x : Arrow α) :
    quadratic (a ++ x :: b) - quadratic (a ++ switched x :: b) =
    C x.sign * (X * linearPart x (a ++ b)) := by
  have h := congrArg (C : ℤ →+* ℤ[X]) (switch_skein a b x)
  rw [map_sub,map_mul] at h
  unfold quadratic linearPart
  rw [add_sub_add_left_eq_sub,← sub_mul,h]
  ring

private theorem linear_zero (x : Arrow α) (d : List (Arrow α))
    (h : ∀ y ∈ d, ¬straddles x y) : linearPart x d = 0 := by
  have he : smoothing x d = 0 := by
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    exact ite_eq_right (h y hy)
  simp [linearPart,he]

/-- The witness for the mixed relation can always be the empty diagram. -/
theorem quadratic_system : Conway (fun _ => True) (quadratic (α := α)) linearPart where
  perm := fun _ _ => trivial
  close := fun _ _ _ _ => trivial
  descending := fun _ _ h => by simp [quadratic,value_descending h]
  knot := fun a b x _ => quadratic_skein a b x
  split := fun x d _ h => linear_zero x d h
  mixed := by
    intro x a b y _ hy
    refine ⟨[],trivial,?_⟩
    have he : smoothing x (a ++ y :: b) - smoothing x (a ++ switched y :: b) = y.sign := by
      simp [smoothing,linkTerm,hy,component_swap hy]
    rw [linearPart,linearPart,← sub_mul,← map_sub,he]
    simp [quadratic,value]

end
end GaussFormula
