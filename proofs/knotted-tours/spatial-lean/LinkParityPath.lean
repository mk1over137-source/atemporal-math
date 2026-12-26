/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LinkParityPiece

/-! # Conway–Gordon parity for polygonal diagrams

Paths are lists of affine pieces. They may run in either direction along
each piece. Summing the crossing formula along a path cancels the terms
at internal vertices in pairs. The rank bound follows for diagrams whose
nonincident edges are in regular position for this projection.
-/

namespace LinkParity

open TriangleRank

noncomputable section

/-- An unoriented chain of pieces between two given points. The list fixes the
summands. Whole chains can also be traversed backwards. -/
inductive Joins : List Piece → Vertex → Vertex → Prop
  | nil (a : Vertex) : Joins [] a a
  | left (e : Piece) {es : List Piece} {b : Vertex} (h : Joins es (e.atX e.r) b) :
      Joins (e :: es) (e.atX e.l) b
  | right (e : Piece) {es : List Piece} {b : Vertex} (h : Joins es (e.atX e.l) b) :
      Joins (e :: es) (e.atX e.r) b
  | reverse {es : List Piece} {a b : Vertex} (h : Joins es a b) : Joins es b a

/-- Count all crossings where the first path passes over the second, modulo two. -/
def crossings (es fs : List Piece) : ZMod 2 :=
  (es.map fun e => (fs.map e.cross).sum).sum

/-- Winding term from the upward ray at a projected vertex. -/
def winding (es : List Piece) (v : Vertex) : ZMod 2 := (es.map (fun e => e.ray v)).sum

variable {es fs : List Piece} {a b c d : Vertex}

theorem Joins.boundary (h : Joins es a b) (F : Vertex → ZMod 2) :
    (es.map (fun e => F (e.atX e.l) + F (e.atX e.r))).sum = F a + F b := by
  induction h with
  | nil => simp [CharTwo.add_self_eq_zero]
  | reverse h ih => rw [ih, add_comm]
  | left e h ih => rw [List.map_cons, List.sum_cons, ih]; grind
  | right e h ih => rw [List.map_cons, List.sum_cons, ih]; grind

private theorem commute (es fs : List Piece) (g : Piece → Piece → ZMod 2) :
    (es.map (fun e => (fs.map (g e)).sum)).sum =
    (fs.map (fun f => (es.map (fun e => g e f)).sum)).sum := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, List.sum_map_add, ih]

private theorem mixed_sum (e : Piece) (hf : Joins fs c d)
    (h : ∀ f ∈ fs, e.Regular f) :
    (fs.map fun f => e.cross f + f.cross e).sum =
      (Piece.before e.l c.x + Piece.before e.l d.x + winding fs (e.atX e.l)) +
      (Piece.before e.r c.x + Piece.before e.r d.x + winding fs (e.atX e.r)) +
      e.ray c + e.ray d := by
  let F (v : Vertex) := Piece.before e.l v.x + Piece.before e.r v.x + e.ray v
  have rule (f : Piece) (hf' : f ∈ fs) :
      e.cross f + f.cross e =
        F (f.atX f.l) + F (f.atX f.r) + f.ray (e.atX e.l) + f.ray (e.atX e.r) := by
    rw [(h f hf').local_rule]
    change _ = Piece.before e.l f.l + Piece.before e.r f.l + e.ray (f.atX f.l) +
      (Piece.before e.l f.r + Piece.before e.r f.r + e.ray (f.atX f.r)) + _ + _
    ac_rfl
  rw [List.map_congr_left rule, List.sum_map_add, List.sum_map_add, hf.boundary F]
  unfold F winding
  ac_rfl

/-- The endpoint formula for any two polygonal paths, with every internal
vertex removed by mod-two cancellation. -/
theorem Joins.crossing_rule (he : Joins es a b) (hf : Joins fs c d)
    (h : ∀ e ∈ es, ∀ f ∈ fs, e.Regular f) :
    crossings es fs + crossings fs es =
      Piece.before a.x c.x + Piece.before a.x d.x + Piece.before b.x c.x +
      Piece.before b.x d.x + winding es c + winding es d + winding fs a + winding fs b := by
  let F (v : Vertex) := Piece.before v.x c.x + Piece.before v.x d.x + winding fs v
  unfold crossings
  rw [commute fs es Piece.cross, ← List.sum_map_add]
  have rule (e : Piece) (he' : e ∈ es) :
      (fs.map e.cross).sum + (fs.map fun f => f.cross e).sum =
        F (e.atX e.l) + F (e.atX e.r) + e.ray c + e.ray d := by
    rw [← List.sum_map_add]
    exact mixed_sum e hf (h _ he')
  rw [List.map_congr_left rule, List.sum_map_add, List.sum_map_add, he.boundary F]
  unfold F winding
  grind

variable {α : Type*} [DecidableEq α]

/-- Reduction of the polygonal crossing data to the four-endpoint rule. -/
theorem projected_diagram (p : α → Vertex) (g : Finset α → List Piece)
    (hx : Function.Injective (fun i => (p i).x))
    (hj : ∀ i j, i ≠ j → Joins (g {i,j}) (p i) (p j))
    (hr : ∀ i j k l, [i,j,k,l].Nodup → ∀ e ∈ g {i,j}, ∀ f ∈ g {k,l}, e.Regular f) :
    Diagram (fun i j => Piece.before (p i).x (p j).x)
      (fun T i => winding (g T) (p i)) (fun T U => crossings (g T) (g U)) := by
  constructor
  · intro i j hij
    have h : (p i).x ≠ (p j).x := hx.ne hij
    unfold Piece.before
    grind
  · intro i j k l h
    exact (hj i j (by simp at h; grind)).crossing_rule
      (hj k l (by simp at h; grind)) (hr i j k l h)

/-- The rank bound for a complete graph drawn by these spatial polygonal paths. -/
theorem polygon_rank_bound [Fintype α] (p : α → Vertex) (g : Finset α → List Piece)
    (hx : Function.Injective (fun i => (p i).x))
    (hj : ∀ i j, i ≠ j → Joins (g {i,j}) (p i) (p j))
    (hr : ∀ i j k l, [i,j,k,l].Nodup → ∀ e ∈ g {i,j}, ∀ f ∈ g {k,l}, e.Regular f) :
    Fintype.card α ≤ 12 * linkRank (link (fun T U => crossings (g T) (g U))) + 8 :=
  (projected_diagram p g hx hj hr).rank_bound

end
end LinkParity
