module

public import FccBrick

/-! An integer certificate for any four corners after an even translation and
an optional central inversion. -/

@[expose] public section

open Finset
open scoped Classical

namespace Fcc

/-- Twice the prescribed weight, computed in integer coordinates. -/
def cornerValue (z : Fin 3 → ℤ) : ℤ := if Even (z 0 + z 1 + z 2) then 1 else 0

/-- Verify a tetrahedral edge or a radius of an octahedron. -/
def cornerPair (u v : Fin 3 → ℤ) : Prop :=
  0 < cornerValue u + cornerValue v ∧
    (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2 = cornerValue u + cornerValue v

private theorem cornerWeight {b : Fin 3 → ℤ} {d : ℤ} (hb : Even (∑ i, b i))
    (hd : d = 1 ∨ d = -1) (u : Fin 3 → ℤ) :
    (cornerValue u : ℝ) = 2 * nodeWeight (brickPoint b d u) := by
  unfold cornerValue nodeWeight
  rw [brickSite hb hd]
  split <;> norm_num

private theorem cornerEdge {b : Fin 3 → ℤ} {d : ℤ} (hb : Even (∑ i, b i))
    (hd : d = 1 ∨ d = -1) {u v : Fin 3 → ℤ} (hp : cornerPair u v) :
    brickPoint b d u ≠ brickPoint b d v ∧
      reducedDist nodeWeight (brickPoint b d u) (brickPoint b d v) = 0 := by
  have hw := brickDist hd b u v
  rw [hp.2, Int.cast_add] at hw
  constructor
  · intro he
    have h : (0 : ℝ) < ↑(cornerValue u) + ↑(cornerValue v) := by exact_mod_cast hp.1
    rw [he, dist_self] at hw
    linarith
  rw [cornerWeight hb hd u, cornerWeight hb hd v] at hw
  unfold reducedDist
  linarith

private theorem sixEdges (a b c d : Point) (ha : a ∈ gridNodes) (hb : b ∈ gridNodes)
    (hc : c ∈ gridNodes) (hd : d ∈ gridNodes)
    (hab : a ≠ b ∧ reducedDist nodeWeight a b = 0)
    (hac : a ≠ c ∧ reducedDist nodeWeight a c = 0)
    (had : a ≠ d ∧ reducedDist nodeWeight a d = 0)
    (hbc : b ≠ c ∧ reducedDist nodeWeight b c = 0)
    (hbd : b ≠ d ∧ reducedDist nodeWeight b d = 0)
    (hcd : c ≠ d ∧ reducedDist nodeWeight c d = 0) : meshSimplex {a, b, c, d} := by
  refine ⟨?_, ?_, ?_⟩
  · simp [hab.1, hac.1, had.1, hbc.1, hbd.1, hcd.1]
  · simp [Set.insert_subset_iff, ha, hb, hc, hd]
  have sym (x y : Point) : reducedDist nodeWeight x y = reducedDist nodeWeight y x := by
    rw [reducedDist, reducedDist, dist_comm, sub_right_comm]
  intro x hx y hy hne
  simp only [mem_insert, mem_singleton] at hx hy
  grind

/-- The six checks are independent of the cube and its orientation. -/
theorem cornerSimplex {b : Fin 3 → ℤ} {d : ℤ} (hb : Even (∑ i, b i)) (hd : d = 1 ∨ d = -1)
    (p q r s : Fin 3 → ℤ)
    (h : cornerPair p q ∧ cornerPair p r ∧ cornerPair p s ∧
      cornerPair q r ∧ cornerPair q s ∧ cornerPair r s) :
    meshSimplex {brickPoint b d p, brickPoint b d q, brickPoint b d r, brickPoint b d s} := by
  obtain ⟨hpq, hpr, hps, hqr, hqs, hrs⟩ := h
  exact sixEdges _ _ _ _ ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩
    (cornerEdge hb hd hpq) (cornerEdge hb hd hpr) (cornerEdge hb hd hps)
    (cornerEdge hb hd hqr) (cornerEdge hb hd hqs) (cornerEdge hb hd hrs)

end Fcc
