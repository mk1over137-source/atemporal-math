/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import EightTrialsSpatial

/-! # The traversal order of visits to a polygonal path

A list in traversal order separates a crossing's side index from its
horizontal coordinate within the side. The coordinates used for leftward
travel are negated, so both kinds of travel use the same strict ordering.
-/

open LinkParity

namespace EightTrials

/-- One straight side together with the direction of travel. -/
structure Step where
  /-- Supporting segment oriented by increasing horizontal coordinate. -/
  piece : Piece
  /-- True means travel to the right. -/
  right : Bool

/-- Reverse a traversal of one side. -/
def backwards (p : Step) : Step := ⟨p.piece, !p.right⟩

/-- Reverse an entire path, reversing both direction and order of sides. -/
def backtrack (p : List Step) : List Step := p.reverse.map backwards

theorem backtrack_backtrack (p : List Step) : backtrack (backtrack p) = p := by
  have h : backwards ∘ backwards = id := by
    funext x
    simp [backwards]
  simp [backtrack,List.map_reverse,h]

/-- Orientation sign relative to the rightward supporting segment. -/
def stepSign (p : Step) : ℤ := if p.right then 1 else -1

/-- Evaluate a signed chain in traversal order. -/
def chainSum (p : List Step) (f : Piece → ℤ) : ℤ :=
  (p.map fun u => stepSign u * f u.piece).sum

theorem backtrack_sum (p : List Step) (f : Piece → ℤ) :
    chainSum (backtrack p) f = -chainSum p f := by
  have h : (fun u : Step => stepSign u * f u.piece) ∘ backwards =
      fun u => -1 * (stepSign u * f u.piece) := by
    funext u
    cases u with
    | mk x b => cases b <;> simp [backwards,stepSign]
  rw [chainSum,backtrack,List.map_map,h,List.map_reverse,List.sum_reverse,List.sum_map_mul_left]
  simp [chainSum]

/-- An explicit traversal of the sides joining the two indicated vertices.
The last constructor reverses the actual order used to compare visits. -/
inductive Walks : List Piece → Vertex → Vertex → List Step → Prop
  | nil (a : Vertex) : Walks [] a a []
  | left (e : Piece) {es : List Piece} {b : Vertex} {p : List Step}
      (h : Walks es (e.atX e.r) b p) :
      Walks (e :: es) (e.atX e.l) b (⟨e,true⟩ :: p)
  | right (e : Piece) {es : List Piece} {b : Vertex} {p : List Step}
      (h : Walks es (e.atX e.l) b p) :
      Walks (e :: es) (e.atX e.r) b (⟨e,false⟩ :: p)
  | reverse {es : List Piece} {a b : Vertex} {p : List Step}
      (h : Walks es a b p) : Walks es b a (backtrack p)

theorem explicit_walk {es : List Piece} {a b : Vertex} {T : Eval}
    (h : Orients es a b T) : ∃ p, Walks es a b p ∧ ∀ f, chainSum p f = T f := by
  induction h with
  | nil a => exact ⟨[],.nil a,by simp [chainSum]⟩
  | left e _ ih =>
    obtain ⟨p,hp,hs⟩ := ih
    refine ⟨_,.left e hp,?_⟩
    simp [chainSum,stepSign] at hs
    simp [chainSum,stepSign,hs]
  | right e _ ih =>
    obtain ⟨p,hp,hs⟩ := ih
    refine ⟨_,.right e hp,?_⟩
    simp [chainSum,stepSign] at hs
    simp [chainSum,stepSign,hs,sub_eq_add_neg,add_comm]
  | reverse _ ih =>
    obtain ⟨p,hp,hs⟩ := ih
    exact ⟨_,.reverse hp,fun f => by rw [backtrack_sum,hs,AddMonoidHom.neg_apply]⟩


variable {n : ℕ} {v : Fin n → Vertex} {g : Finset (Fin n) → List Piece}
  {J : Fin n → Fin n → Eval}

/-- Oriented lists for every edge, with consistent choices in opposite
directions and the prescribed signed sum for every test function. -/
structure Travels (v : Fin n → Vertex) (g : Finset (Fin n) → List Piece)
    (J : Fin n → Fin n → Eval) (p : Fin n → Fin n → List Step) : Prop where
  reverse : ∀ i j, p i j = backtrack (p j i)
  path : ∀ i j, i ≠ j → Walks (g {i,j}) (v i) (v j) (p i j)
  evaluates : ∀ i j f, chainSum (p i j) f = J i j f

theorem travels_exists (h : Network v g J) : ∃ p, Travels v g J p := by
  have exists_path (i j : Fin n) : ∃ p, i < j →
      Walks (g {i,j}) (v i) (v j) p ∧ ∀ f, chainSum p f = J i j f := by
    by_cases e : i < j
    · obtain ⟨p,hp⟩ := explicit_walk (h.path i j e.ne)
      exact ⟨p,fun _ => hp⟩
    exact ⟨[],fun c => (e c).elim⟩
  choose P hP using exists_path
  refine ⟨fun i j => if i < j then P i j else if j < i then backtrack (P j i) else [],?_,?_,?_⟩
  · intro i j
    rcases lt_trichotomy i j with a|rfl|a
    · rw [ite_eq_left a,ite_eq_right (not_lt.mpr a.le),ite_eq_left a,backtrack_backtrack]
    · simp [backtrack]
    rw [ite_eq_right (not_lt.mpr a.le),ite_eq_left a,ite_eq_left a]
  · intro i j e
    rcases e.lt_or_gt with a|a
    · rw [ite_eq_left a]
      exact (hP i j a).1
    rw [ite_eq_right (not_lt.mpr a.le),ite_eq_left a,Finset.pair_comm i j]
    exact .reverse (hP j i a).1
  intro i j f
  rcases lt_trichotomy i j with a|rfl|a
  · rw [ite_eq_left a]
    exact (hP i j a).2 f
  · have e := DFunLike.congr_fun (h.reverse i i) f
    rw [AddMonoidHom.neg_apply] at e
    simp [chainSum]
    omega
  rw [ite_eq_right (not_lt.mpr a.le),ite_eq_left a,backtrack_sum,(hP j i a).2,
    h.reverse i j,AddMonoidHom.neg_apply]

/-- Within one tour edge, order visits first by side and then in the
direction in which that side is traversed. -/
abbrev Time := ℕ ×ₗ ℝ

/-- The timestamp of a crossing at horizontal coordinate x on this indexed step. -/
noncomputable def visit (e : Step × ℕ) (x : ℝ) : Time :=
  toLex (e.2, if e.1.right then x else -x)

theorem visit_lt (e f : Step × ℕ) (x y : ℝ) :
    visit e x < visit f y ↔ e.2 < f.2 ∨ e.2 = f.2 ∧
      (if e.1.right then x else -x) < (if f.1.right then y else -y) :=
  Prod.Lex.toLex_lt_toLex

theorem visit_same (e : Step × ℕ) (x y : ℝ) :
    visit e x < visit e y ↔ if e.1.right then x < y else y < x := by
  rw [visit_lt]
  cases h : e.1.right <;> simp

/-- One overcrossing together with the two local encounter times. -/
structure Hit where
  /-- Local time on the overpassing edge. -/
  over : Time
  /-- Local time on the underpassing edge. -/
  under : Time
  /-- Writhe sign from the two directions of traversal. -/
  weight : ℤ

/-- If the first side passes above the second, record their meeting. -/
noncomputable def meet (e f : Step × ℕ) : List Hit := by
  classical
  exact if h : e.1.piece.Over f.1.piece then
    [⟨visit e h.choose, visit f h.choose, stepSign e.1 *
      (stepSign f.1 * signedOver e.1.piece f.1.piece)⟩] else []

/-- All directed crossings from the first edge over the second.
Encounter times record the positions within the edges, independently of
the enumeration order of this list. -/
noncomputable def hits (p q : List Step) : List Hit :=
  p.zipIdx.flatMap fun e => q.zipIdx.flatMap (meet e)

theorem meet_weight (e f : Step × ℕ) :
    ((meet e f).map Hit.weight).sum =
      stepSign e.1 * (stepSign f.1 * signedOver e.1.piece f.1.piece) := by
  unfold meet
  split
  · simp
  next h => simp [signedOver,h]

private theorem weight_flatMap {α : Type} (p : List α) (f : α → List Hit) :
    ((p.flatMap f).map Hit.weight).sum =
      (p.map fun e => ((f e).map Hit.weight).sum).sum := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [ih]

private theorem sum_indexed (p : List Step) (f : Step → ℤ) :
    (p.zipIdx.map fun u => f u.1).sum = (p.map f).sum := by
  have h := congrArg (List.map f) (List.zipIdx_map_fst 0 p)
  rw [List.map_map] at h
  exact congrArg List.sum h

private theorem sum_inside (e : Step × ℕ) (q : List Step) :
    ((q.zipIdx.flatMap (meet e)).map Hit.weight).sum =
      stepSign e.1 * chainSum q (signedOver e.1.piece) := by
  rw [weight_flatMap]
  simp only [meet_weight,List.sum_map_mul_left]
  rw [sum_indexed q (fun f => stepSign f * signedOver e.1.piece f.piece)]
  rfl

theorem hits_weight (p q : List Step) :
    ((hits p q).map Hit.weight).sum =
    chainSum p (fun e => chainSum q (signedOver e)) := by
  rw [hits,weight_flatMap]
  simp only [sum_inside]
  exact sum_indexed p (fun u => stepSign u * chainSum q (signedOver u.piece))

theorem path_weight {p : Fin n → Fin n → List Step} (h : Travels v g J p)
    (a b c d : Fin n) :
    ((hits (p a b) (p c d)).map Hit.weight).sum = pathCross J a b c d := by
  simp only [hits_weight,h.evaluates,pathCross]

/-- On a regular pair the meeting coordinate is unique. In particular
the two visit times do not depend on a choice of witness to the crossing. -/
theorem meet_at (e f : Step × ℕ) (hr : e.1.piece.Regular f.1.piece)
    (x : ℝ) (hx : x ∈ e.1.piece.overlap f.1.piece)
    (hy : (e.1.piece.atX x).y = (f.1.piece.atX x).y)
    (hz : (f.1.piece.atX x).z < (e.1.piece.atX x).z) :
    meet e f = [⟨visit e x,visit f x,stepSign e.1 *
      (stepSign f.1 * signedOver e.1.piece f.1.piece)⟩] := by
  have h : e.1.piece.Over f.1.piece := ⟨x,hx,hy,hz⟩
  have ne := Piece.slope_ne hr hx hy
  have eq (y : ℝ) (h' : (e.1.piece.atX y).y = (f.1.piece.atX y).y) :
      (e.1.piece.m - f.1.piece.m) * (y - x) = 0 := by
    simp only [Piece.atX] at hy h'
    linarith
  have h' := mul_eq_zero.mp (eq _ h.choose_spec.2.1)
  rw [meet,dite_eq_left h,sub_eq_zero.mp (h'.resolve_left (sub_ne_zero.mpr ne))]

/-- Every recorded hit has two visits at a genuine overcrossing of
the indicated sides and unit absolute weight. -/
theorem hits_sound {p q : List Step} {u : Hit} (h : u ∈ hits p q) :
    ∃ e ∈ p.zipIdx, ∃ f ∈ q.zipIdx, ∃ x ∈ e.1.piece.overlap f.1.piece,
      (e.1.piece.atX x).y = (f.1.piece.atX x).y ∧
      (f.1.piece.atX x).z < (e.1.piece.atX x).z ∧
      u.over = visit e x ∧ u.under = visit f x ∧ |u.weight| = 1 := by
  obtain ⟨e,he,hu⟩ := List.mem_flatMap.mp h
  obtain ⟨f,hf,hu⟩ := List.mem_flatMap.mp hu
  unfold meet at hu
  split at hu
  next ho =>
    obtain rfl := List.mem_singleton.mp hu
    obtain ⟨hx,hy,hz⟩ := ho.choose_spec
    refine ⟨e,he,f,hf,_,hx,hy,hz,rfl,rfl,?_⟩
    simp [stepSign,signedOver,ho]
    split_ifs <;> simp
  simp at hu

end EightTrials
