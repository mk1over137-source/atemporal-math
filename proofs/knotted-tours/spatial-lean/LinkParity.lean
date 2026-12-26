/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import TriangleRank

/-! # Mod-two triangle links from planar crossings

For two disjoint triangles, count the crossings at which the first triangle
passes over the second. The sum of the directed crossing counts of two edges
comes from the alternation of endpoints in a reference order and four bits
for the winding of each edge about the endpoints of the other.
-/
namespace LinkParity

open Finset TriangleRank

variable {α : Type*} [DecidableEq α]

/-- The mod-two linking table of a crossing diagram. -/
def link (C : Link α) : Link α :=
  fun T U => ∑ i ∈ T, ∑ j ∈ U, C (T.erase i) (U.erase j)

private theorem triple (f : Finset α → ZMod 2) {a b c : α} (h : [a,b,c].Nodup) :
    ∑ i ∈ ({a,b,c} : Finset α), f (({a,b,c} : Finset α).erase i) =
    f {b,c} + (f {a,c} + f {a,b}) := by
  simp at h
  rw [sum_insert (by simp; grind), sum_pair (by grind)]
  rw [erase_insert (by simp; grind), erase_insert_of_ne (by grind),
    erase_insert (by simp; grind), erase_insert_of_ne (by grind),
    erase_insert_of_ne (by grind), erase_singleton]
  rfl

/-- Additivity over the three edges of the triangle on the left. -/
theorem tetra (C : Link α) : Tetra (link C) := by
  intro i p x y a b c h
  simp at h
  let f (e : Finset α) := ∑ j ∈ ({a,b,c} : Finset α), C e (({a,b,c} : Finset α).erase j)
  unfold link
  rw [triple f (a := i) (b := p) (c := x) (by simp; grind),
    triple f (a := i) (b := p) (c := y) (by simp; grind),
    triple f (a := i) (b := x) (c := y) (by simp; grind),
    triple f (a := p) (b := x) (c := y) (by simp; grind)]
  grind

private theorem flip_link (C : Link α) : flip (link C) = link (flip C) := by
  funext T U
  exact sum_comm

/-- Additivity in the second variable does not require any symmetry assumption. -/
theorem tetra_flip (C : Link α) : Tetra (flip (link C)) := by
  rw [flip_link]
  exact tetra _

/-- The crossing sum of one edge against a triangle. -/
def row (C : Link α) (e : Finset α) (d x y : α) : ZMod 2 :=
  C e {x,y} + (C e {d,y} + C e {d,x})

/-- The nine directed edge-pair counts of a triangle pair. -/
theorem expand (C : Link α) {a b c d x y : α} (h : [a,b,c].Nodup) (g : [d,x,y].Nodup) :
    link C {a,b,c} {d,x,y} =
      row C {b,c} d x y + (row C {a,c} d x y + row C {a,b} d x y) := by
  unfold link row
  rw [triple (fun e => ∑ j ∈ ({d,x,y} : Finset α), C e (({d,x,y} : Finset α).erase j)) h,
    triple _ g, triple _ g, triple _ g]


/-- For each pair of independent edges the unsigned crossing parity consists
of endpoint alternation plus the vertex crossings of the two edge deformations.
The first bit table can come from any total order. -/
def EdgeRule (D : α → α → ZMod 2) (W : Finset α → α → ZMod 2) (C : Link α) : Prop :=
  ∀ a b c d, [a,b,c,d].Nodup →
    C {a,b} {c,d} + C {c,d} {a,b} =
      D a c + D a d + D b c + D b d + W {a,b} c + W {a,b} d + W {c,d} a + W {c,d} b

/-- A diagram combines the local crossing rule with the complementary order bits. -/
def Diagram (D : α → α → ZMod 2) (W : Finset α → α → ZMod 2) (C : Link α) : Prop :=
  (∀ a b, a ≠ b → D a b + D b a = 1) ∧ EdgeRule D W C

variable {D : α → α → ZMod 2} {W : Finset α → α → ZMod 2} {C : Link α}

/-- For two disjoint closed triangles, counting either strand above gives the same parity. -/
theorem EdgeRule.symm (h : EdgeRule D W C) {a b c d x y : α} (h₁ : [a,b,c,d,x,y].Nodup) :
    link C {a,b,c} {d,x,y} = link C {d,x,y} {a,b,c} := by
  simp at h₁
  have f : [a,b,c].Nodup := by simp; grind
  have g : [d,x,y].Nodup := by simp; grind
  rw [expand C f g, expand C g f]
  unfold row
  have h₁₁ := h a b d x (by simp; grind)
  have h₁₂ := h a b d y (by simp; grind)
  have h₁₃ := h a b x y (by simp; grind)
  have h₂₁ := h a c d x (by simp; grind)
  have h₂₂ := h a c d y (by simp; grind)
  have h₂₃ := h a c x y (by simp; grind)
  have h₃₁ := h b c d x (by simp; grind)
  have h₃₂ := h b c d y (by simp; grind)
  have h₃₃ := h b c x y (by simp; grind)
  grind

private def boundary (W : Finset α → α → ZMod 2) (a b c : α) : ZMod 2 :=
  W {a,b} c + W {a,c} b + W {b,c} a

private def quadruple (C : Link α) (a b c d : α) : ZMod 2 :=
  (C {a,b} {c,d} + C {c,d} {a,b}) + (C {a,c} {b,d} + C {b,d} {a,c}) +
    (C {a,d} {b,c} + C {b,c} {a,d})

private theorem Diagram.four (h : Diagram D W C) {a b c d : α} (hw : [a,b,c,d].Nodup) :
    quadruple C a b c d =
      1 + boundary W a b c + boundary W a b d + boundary W a c d + boundary W b c d := by
  unfold quadruple boundary
  rw [h.2 a b c d hw]
  simp at hw
  rw [h.2 a c b d (by simp; grind), h.2 a d b c (by simp; grind)]
  have h₁ := h.1 b c (by grind)
  have h₂ := h.1 b d (by grind)
  have h₃ := h.1 c d (by grind)
  grind

private theorem Diagram.five (h : Diagram D W C) {a b c d e : α} (hw : [a,b,c,d,e].Nodup) :
    quadruple C a b c d + quadruple C a b c e + quadruple C a b d e +
    quadruple C a c d e + quadruple C b c d e = 1 := by
  simp at hw
  rw [h.four (a := a) (b := b) (c := c) (d := d) (by simp; grind),
    h.four (a := a) (b := b) (c := c) (d := e) (by simp; grind),
    h.four (a := a) (b := b) (c := d) (d := e) (by simp; grind),
    h.four (a := a) (b := c) (c := d) (d := e) (by simp; grind),
    h.four (a := b) (b := c) (c := d) (d := e) (by simp; grind)]
  grind


/-- Conway–Gordon parity. Place the triangle containing the first vertex
on the left. Terms involving that vertex occur twice in the same direction.
Every remaining independent pair contributes its unsigned crossing parity. -/
theorem Diagram.parity (h : Diagram D W C) : Parity (link C) := by
  intro a b c d x y hw
  simp at hw
  have eq := h.five (a := b) (b := c) (c := d) (d := x) (e := y) (by simp; grind)
  rw [h.2.symm (a := b) (b := x) (c := y) (d := a) (x := c) (y := d) (by simp; grind),
    h.2.symm (a := c) (b := x) (c := y) (d := a) (x := b) (y := d) (by simp; grind),
    h.2.symm (a := d) (b := x) (c := y) (d := a) (x := b) (y := c) (by simp; grind)]
  refine Eq.trans ?_ eq
  simp (disch := (simp; grind)) only [expand, row, quadruple]
  grind

/-- Rank estimate for every diagram satisfying the independent edge crossing rule. -/
theorem Diagram.rank_bound [Fintype α] (h : Diagram D W C) :
    Fintype.card α ≤ 12 * linkRank (link C) + 8 :=
  TriangleRank.rank_bound _ (tetra _) (tetra_flip _) h.parity

end LinkParity
