/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import AdjacentQuad

/-! # Recognizing the mixed terms of a swap polynomial -/
open Trigap Finset
namespace Adjacency
noncomputable section
variable {r : ℕ}

/-- Indicator of a swap. -/
def bit (b : Bool) : ℝ := if b then 1 else 0

/-- The bilinear part. Terms in only one of the two vectors may be arbitrary. -/
def bilinear (a : Fin r → Fin r → ℝ) (x y : Swaps r) : ℝ :=
  ∑ j, (∑ i, a i j * bit (x i)) * bit (y j)

/-- Decomposition according to the groups that each term uses. -/
def Expansion (f : Input r → ℝ) (a : Fin r → Fin r → ℝ) : Prop :=
  ∃ u v : Swaps r → ℝ, ∀ x, f x = u (x 0) + v (x 1) + bilinear a (x 0) (x 1)

private theorem linear_sub (a : Fin r → Fin r → ℝ) (x y : Swaps r) (j : Fin r) :
    (∑ i, a i j * diff (x i,y i)) =
      (∑ i, a i j * bit (x i)) - (∑ i, a i j * bit (y i)) := by
  simp only [bit,diff,mul_sub,Finset.sum_sub_distrib]

theorem Expansion.mixed {f : Input r → ℝ} {a : Fin r → Fin r → ℝ} (h : Expansion f a) :
    Mixed f a := by
  obtain ⟨u,v,he⟩ := h
  intro p
  simp only [ShuffleCS.cube,he,Fin.tail,Fin.cons_zero]
  change (u (p 0).1 + v (p 1).1 + bilinear a (p 0).1 (p 1).1 -
    (u (p 0).2 + v (p 1).1 + bilinear a (p 0).2 (p 1).1)) -
    (u (p 0).1 + v (p 1).2 + bilinear a (p 0).1 (p 1).2 -
    (u (p 0).2 + v (p 1).2 + bilinear a (p 0).2 (p 1).2)) = _
  simp_rw [linear_sub]
  simp only [bilinear,bit,diff,sub_mul,mul_sub,Finset.sum_sub_distrib]
  abel

end
end Adjacency
