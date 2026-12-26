/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import ShuffleOrder

/-! # Crossing products after the two list permutations
Each group has three roles. The first bit exchanges the first two roles,
then the second bit places the last role before both. The final shared
list lies after every group. -/

namespace ShuffleCS
open Equiv Finset Trigap
open scoped BigOperators
noncomputable section

variable {I A D : Type*} [LinearOrder I] {n : ℕ}

/-- List number within a group, counting from zero, after both permutations. -/
def listRank (s t : Bool) (r : Fin 3) : ℕ :=
  if r = 2 then (if t then 0 else 2)
  else (if t then 1 else 0) + (if s then 1 - r.val else r.val)

/-- Lexicographic traversal order of two lists. -/
def earlier (s t : I → Bool) (i j : I) (r u : Fin 3) : Prop :=
  i < j ∨ (i = j ∧ listRank (s i) (t i) r < listRank (s j) (t j) u)

/-- Sort the first three positions in traversal order. In each branch
the outer two link with each other and the middle one with d. -/
def opposite (l : Fin n → Fin n → ℝ) (m : Fin n → D → ℝ)
    (s t : I → Bool) (i j k : I) (a b c : Fin n) (d : D) : ℝ := by
  classical
  exact if earlier s t i j 0 1 then
    if earlier s t j k 1 2 then l a c * m b d
    else if earlier s t i k 0 2 then l a b * m c d
    else l c b * m a d
  else
    if earlier s t i k 0 2 then l b c * m a d
    else if earlier s t j k 1 2 then l b a * m c d
    else l c a * m b d

/-- Contract the doubled determinant with the common final vector and
multiply by the real frequency. -/
def pairTensor [Fintype D] (l : Fin n → Fin n → ℝ) (m : Fin n → D → ℝ)
    (r : ℝ) (x : Bits D) (a b c : Fin n) : ℝ :=
  r * ∑ d, (2 * (l a c * m b d - l b c * m a d)) * diff (x d)

/-- Fourth differences before taking either order difference. The four
coordinates range over all selected lists and the final shared list. -/
def fourthSum [Fintype I] [Fintype A] [Fintype D] (e : Fin 3 × I × A ↪ Fin n)
    (π : Perm (Fin n)) (l : Fin n → Fin n → ℝ) (m : Fin n → D → ℝ)
    (p : Sample A A A D I) (s t : I → Bool) : ℝ :=
  ∑ a : I × A, ∑ b : I × A, ∑ c : I × A, ∑ d : D,
    diff (row p.1 a.1 a.2) * diff (row p.2.1 b.1 b.2) *
    diff (row p.2.2.1 c.1 c.2) * diff (pairs p.2.2.2.1 d) *
    opposite l m s t a.1 b.1 c.1 (π (e (0,a))) (π (e (1,b))) (π (e (2,c))) d

end
end ShuffleCS
