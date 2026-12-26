/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LinkClip

/-! # Cancellation of vertical shear terms on closed chains -/

namespace LinkParity

open PlaneNull TriangleRank Finset

noncomputable section

/-- Every endpoint occurs an even number of times. -/
def Closed (A : List Side) : Prop :=
  ∀ Q : Point → ZMod 2, (A.map fun e => Q e.p + Q e.q).sum = 0

theorem Route.boundary {A : List Side} {p q : Point} (h : Route A p q) (Q : Point → ZMod 2) :
    (A.map fun e => Q e.p + Q e.q).sum = Q p + Q q := by
  induction h with
  | nil => simp [CharTwo.add_self_eq_zero]
  | cons e _ ih => rw [List.map_cons, List.sum_cons, ih]; grind
  | reverse _ ih => rw [ih,add_comm]

theorem Route.closed {A : List Side} {p : Point} (h : Route A p p) : Closed A := by
  intro Q
  rw [h.boundary, CharTwo.add_self_eq_zero]

private def balanced (es : List Piece) : Prop :=
  ∀ P : Vertex → ZMod 2, (es.map fun e => P (e.atX e.l) + P (e.atX e.r)).sum = 0

private theorem Closed.render {A : List Side} (h : Closed A) {F : Frame} {S : Set Point}
    (g : F.Good S) (ha : ∀ e ∈ A, e.On S) : balanced (A.map F.render) := by
  intro P
  rw [List.map_map, ← h (fun p => P (vertex (F.apply p)))]
  congr 1
  apply List.map_congr_left
  intro e he
  simp only [Function.comp_apply,Frame.displayed g (ha _ he)]
  have hh := g.1.ne (ha _ he).1 (ha _ he).2 e.ne
  let f := piece (F.apply e.p,F.apply e.q) hh
  change P (f.atX (min (F.X e.p) (F.X e.q))) + P (f.atX (max (F.X e.p) (F.X e.q))) = _
  rw [← (endpoints hh).1, ← (endpoints hh).2]
  rcases hh.lt_or_gt with he|he
  · rw [min_eq_left he.le,max_eq_right he.le]
    rfl
  · rw [min_eq_right he.le,max_eq_left he.le,add_comm]
    rfl

variable {es fs : List Piece}

private def hi (r : ℝ) (fs : List Piece) (p : Vertex) :=
  (fs.map fun f => Piece.upper r f p).sum

private theorem tilt_one (r : ℝ) (e : Piece) (hf : balanced fs)
    (h : ∀ f ∈ fs, e.Regular f)
    (g : ∀ f ∈ fs, (e.tilt r).Regular (f.tilt r)) :
    (fs.map e.cross).sum + (fs.map fun f => (e.tilt r).cross (f.tilt r)).sum =
      hi r fs (e.atX e.l) + hi r fs (e.atX e.r) := by
  have eq (f : Piece) (hf' : f ∈ fs) :
      e.cross f + (e.tilt r).cross (f.tilt r) =
      Piece.upper r f (e.atX e.l) + Piece.upper r f (e.atX e.r) +
        (Piece.lower r e (f.atX f.l) + Piece.lower r e (f.atX f.r)) := by
    rw [Piece.tilt_rule r (h _ hf') (g _ hf'), add_assoc]
  rw [← List.sum_map_add, List.map_congr_left eq, List.sum_map_add,
    hf (Piece.lower r e), add_zero, List.sum_map_add]
  rfl

private theorem tilt_sum (r : ℝ) (he : balanced es) (hf : balanced fs)
    (h : ∀ e ∈ es, ∀ f ∈ fs, e.Regular f)
    (g : ∀ e ∈ es, ∀ f ∈ fs, (e.tilt r).Regular (f.tilt r)) :
    crossings es fs + crossings (es.map (Piece.tilt r)) (fs.map (Piece.tilt r)) =
      0 := by
  unfold crossings
  simp only [List.map_map, Function.comp_def]
  rw [← List.sum_map_add,
    List.map_congr_left (fun e h' => tilt_one r e hf (h e h') (g e h')),
    he (hi r fs)]

/-- Change the ordinate by a multiple of depth. -/
def Frame.raise (F : Frame) (r : ℝ) : Frame := ⟨F.a,F.b,F.c + r⟩

theorem Frame.raise_render (F : Frame) (r : ℝ) (e : Side) (he : F.X e.p ≠ F.X e.q) :
    (F.raise r).render e = (F.render e).tilt r := by
  rw [render,dite_eq_left (show (F.raise r).X e.p ≠ (F.raise r).X e.q from he),
    render, dite_eq_left he]
  have hn : F.apply e.q 0 - F.apply e.p 0 ≠ 0 := sub_ne_zero.mpr he.symm
  have hv (p : Point) : (F.raise r).apply p 1 = F.apply p 1 + r * F.apply p 2 := by
    simp [raise,apply]
    ring
  have hx (p : Point) : (F.raise r).apply p 0 = F.apply p 0 := rfl
  have hz (p : Point) : (F.raise r).apply p 2 = F.apply p 2 := rfl
  simp [piece,Piece.tilt,hv,hx,hz]
  constructor <;> field_simp <;> ring

/-- Variation cancels on any closed pair of polygonal chains, with one
correction from each incidence of a vertex. -/
theorem raise_closed {F : Frame} {S : Set Point} (r : ℝ) (h : F.Good S)
    (h' : (F.raise r).Good S) {E G : List Side}
    (hu : Closed E) (hv : Closed G)
    (he : ∀ e ∈ E, e.On S) (hg : ∀ f ∈ G, f.On S)
    (hd : ∀ e ∈ E, ∀ f ∈ G, Disjoint e.image f.image) :
    crossings (E.map F.render) (G.map F.render) =
      crossings (E.map (F.raise r).render) (G.map (F.raise r).render) := by
  have map (A : List Side) (ha : ∀ e ∈ A, e.On S) :
      A.map (F.raise r).render = (A.map F.render).map (Piece.tilt r) := by
    rw [List.map_map]
    exact List.map_congr_left fun e hm => F.raise_render r e
      (h.1.ne (ha _ hm).1 (ha _ hm).2 e.ne)
  have hr : ∀ e ∈ E.map F.render, ∀ f ∈ G.map F.render, e.Regular f := by
    intro a ha b hb
    obtain ⟨e,he',rfl⟩ := List.mem_map.mp ha
    obtain ⟨f,hg',rfl⟩ := List.mem_map.mp hb
    exact Frame.regular_pair h (he _ he') (hg _ hg') (hd _ he' _ hg')
  have hr' : ∀ e ∈ E.map F.render, ∀ f ∈ G.map F.render, (e.tilt r).Regular (f.tilt r) := by
    intro a ha b hb
    obtain ⟨e,he',rfl⟩ := List.mem_map.mp ha
    obtain ⟨f,hg',rfl⟩ := List.mem_map.mp hb
    rw [← F.raise_render r e (h.1.ne (he _ he').1 (he _ he').2 e.ne),
      ← F.raise_render r f (h.1.ne (hg _ hg').1 (hg _ hg').2 f.ne)]
    exact Frame.regular_pair h' (he _ he') (hg _ hg') (hd _ he' _ hg')
  have eq := tilt_sum r (hu.render h he) (hv.render h hg) hr hr'
  rw [map E he,map G hg]
  grind

end
end LinkParity
