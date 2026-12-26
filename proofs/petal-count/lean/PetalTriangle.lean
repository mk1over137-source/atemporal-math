/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this proof.
-/
import PetalCyclic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Image
import Mathlib.Order.Circular
import Mathlib.Order.WithBot

/-! # Free triangle contractions in the join of two circles

Use circular coordinates on the extended line with a single cut point at infinity.
A join point is either on one factor or on the open segment between two factors.
A triangle is the cone from one factor over a closed proper arc of the other.
The two contractions below require every point of the closed triangle to miss the
remaining edges except possibly at the two endpoints of the replacement edge.

This is the polygonal move definition. The coordinates describe incidences only.
There is no appeal to a theorem identifying move equivalence with ambient isotopy.
-/

namespace PetalTriangle

open PetalCyclic

/-- The two circles are the binding (true) and the pages (false).
The segment parameter always increases from binding to page. -/
inductive Point
  | vertex (axis : Bool) (x : WithTop ℝ)
  | inside (ends : WithTop ℝ × WithTop ℝ) (t : Set.Ioo (0 : ℝ) 1)

/-- Coordinates of the marked points, in the prescribed cyclic order. -/
def mark (a : ℕ) : WithTop ℝ := ↑(a : ℝ)

/-- An oriented choice of closed base arc with designated first and second ends. -/
structure Base where
  /-- The factor that contains this side. -/
  axis : Bool
  /-- The endpoint removed in a corner contraction. -/
  x : ℕ
  /-- The endpoint retained in a corner contraction. -/
  y : ℕ
  /-- Distinct endpoints give a proper, nondegenerate base. -/
  ne : x ≠ y
  /-- If true, take the directed arc from y back to x. -/
  rev : Bool

/-- Reversing the choice takes the other arc with the same endpoints. -/
def Base.contains (B : Base) (u : WithTop ℝ) : Prop :=
  letI := LT.toSBtw (WithTop ℝ)
  u = mark B.x ∨ u = mark B.y ∨
    if B.rev then sbtw (mark B.y) u (mark B.x) else sbtw (mark B.x) u (mark B.y)

/-- First put the base coordinate on its own axis. -/
def pair {α : Type} (axis : Bool) (x p : α) : α × α :=
  if axis then (x, p) else (p, x)

/-- Closed segment between specified coordinates of the binding and page circles. -/
def segment (e : WithTop ℝ × WithTop ℝ) : Set Point :=
  {z | match z with
    | .vertex i x => x = if i then e.1 else e.2
    | .inside f _ => f = e}

/-- All join segments from the base to the apex, including the entire boundary. -/
def disk (B : Base) (p : ℕ) : Set Point :=
  {z | ∃ u, B.contains u ∧ z ∈ segment (pair B.axis u (mark p))}

/-- Polygonal edges may include a base arc during a contraction. -/
inductive Edge
  | ray (ends : ℕ × ℕ)
  | base (arc : Base)

/-- Closed carrier of an edge. -/
def Edge.trace : Edge → Set Point
  | .ray e => segment (mark e.1, mark e.2)
  | .base B => {z | ∃ u, B.contains u ∧ z = .vertex B.axis u}

/-- Only the two fixed ends of the move can touch the rest of the polygon. -/
def Free (B : Base) (p : ℕ) (R : Set Edge) (u v : Point) : Prop :=
  ∀ e ∈ R, ∀ z ∈ e.trace, z ∈ disk B p → z = u ∨ z = v

/-- Two elementary moves, according to whether the deleted corner is the apex
or an endpoint of the base. Each step replaces two sides by the remaining side.
The segment convention accommodates the formal one-entry petal word. -/
inductive Contracts : Set Edge → Prop
  | triangle (B : Base) (p : ℕ) :
      Contracts {.base B, .ray (pair B.axis B.x p), .ray (pair B.axis B.y p)}
  | segment (e : ℕ × ℕ) : Contracts {.ray e}
  | apex (B : Base) (p : ℕ) (R : Set Edge)
      (free : Free B p R (.vertex B.axis (mark B.x)) (.vertex B.axis (mark B.y)))
      (tail : Contracts (insert (.base B) R)) :
      Contracts (insert (.ray (pair B.axis B.x p)) (insert (.ray (pair B.axis B.y p)) R))
  | corner (B : Base) (p : ℕ) (R : Set Edge)
      (free : Free B p R (.vertex B.axis (mark B.y)) (.vertex (!B.axis) (mark p)))
      (tail : Contracts (insert (.ray (pair B.axis B.y p)) R)) :
      Contracts (insert (.base B) (insert (.ray (pair B.axis B.x p)) R))

/-- A finite chain of free triangle contractions starting with only join segments. -/
def Reduces (E : Set (ℕ × ℕ)) : Prop := Contracts (Edge.ray '' E)

private theorem at_mark (B : Base) (i : ℕ) :
    B.contains (mark i) ↔ i = B.x ∨ i = B.y ∨
      if B.rev then turn B.y i B.x else turn B.x i B.y := by
  simp only [Base.contains, mark, WithTop.coe_inj, Nat.cast_inj, sbtw_iff,
    WithTop.coe_lt_coe, Nat.cast_lt, turn]

private theorem meet_segment {s : Bool} {i j u p : WithTop ℝ} {z : Point}
    (h : z ∈ segment (pair s i j)) (k : z ∈ segment (pair s u p)) :
    (i = u ∧ (z = .vertex s i ∨ j = p)) ∨ (j = p ∧ z = .vertex (!s) p) := by
  cases s <;> cases z with
  | vertex b x => cases b <;> simp [segment, pair] at * <;> grind
  | inside e t => simp [segment, pair] at *; grind

private theorem touch {B : Base} {i j p : ℕ} {z : Point}
    (h : z ∈ (Edge.ray (pair B.axis i j)).trace) (k : z ∈ disk B p) :
    (B.contains (mark i) ∧ (z = .vertex B.axis (mark i) ∨ j = p)) ∨
      (j = p ∧ z = .vertex (!B.axis) (mark p)) := by
  obtain ⟨u,hu,hz⟩ := k
  have hl : z ∈ segment (pair B.axis (mark i) (mark j)) := by
    cases ha : B.axis <;> simp [ha, pair, Edge.trace] at h ⊢ <;> exact h
  have hm := meet_segment hl hz
  have he : mark j = mark p ↔ j = p := by simp [mark]
  rw [he] at hm
  rcases hm with ⟨rfl,hv⟩|hv
  · exact .inl ⟨hu,hv⟩
  · exact .inr hv

private theorem unpack {s : Bool} {e : Edge} {E : Set (ℕ × ℕ)} (he : e ∈ Edge.ray '' E) :
    ∃ i j, pair s i j ∈ E ∧ e = .ray (pair s i j) := by
  obtain ⟨⟨a,p⟩,h,rfl⟩ := he
  cases s
  · exact ⟨p,a,h,rfl⟩
  · exact ⟨a,p,h,rfl⟩

private theorem free_apex {B : Base} {p : ℕ} {E : Set (ℕ × ℕ)}
    (clear : ∀ i j, pair B.axis i j ∈ E → j ≠ p ∧
      (B.contains (mark i) → i = B.x ∨ i = B.y)) :
    Free B p (Edge.ray '' E) (.vertex B.axis (mark B.x)) (.vertex B.axis (mark B.y)) := by
  intro e hem z hz hd
  obtain ⟨i,j,he,rfl⟩ := unpack (s := B.axis) hem
  obtain ⟨hne,ht⟩ := clear i j he
  rcases touch hz hd with ⟨hi,hz|h⟩|⟨h,_⟩
  · rcases ht hi with rfl|rfl
    · exact .inl hz
    · exact .inr hz
  · exact (hne h).elim
  · exact (hne h).elim

private theorem free_corner {B : Base} {p : ℕ} {E : Set (ℕ × ℕ)}
    (clear : ∀ i j, pair B.axis i j ∈ E → B.contains (mark i) → i = B.y)
    (fresh : pair B.axis B.y p ∉ E) :
    Free B p (Edge.ray '' E) (.vertex B.axis (mark B.y)) (.vertex (!B.axis) (mark p)) := by
  intro e hem z hz hd
  obtain ⟨i,j,he,rfl⟩ := unpack (s := B.axis) hem
  rcases touch hz hd with ⟨hi,hz|rfl⟩|⟨_,hz⟩
  · exact .inl (by rwa [clear i j he hi] at hz)
  · rw [clear i _ he hi] at he
    exact (fresh he).elim
  · exact .inr hz

/-- Contract first to the base arc, then across the other cone on that same arc. -/
private theorem double (B : Base) {p q : ℕ} {E : Set (ℕ × ℕ)} (hpq : p ≠ q)
    (clear : ∀ i j, pair B.axis i j ∈ E → j ≠ q ∧ (B.contains (mark i) → i = B.y))
    (fresh : pair B.axis B.y p ∉ E) (sm : Reduces (insert (pair B.axis B.y p) E)) :
    Reduces (insert (pair B.axis B.x p)
      (insert (pair B.axis B.x q) (insert (pair B.axis B.y q) E))) := by
  unfold Reduces at sm ⊢
  rw [Set.image_insert_eq] at sm
  rw [Set.insert_comm, Set.insert_comm (pair B.axis B.x p), Set.image_insert_eq,
    Set.image_insert_eq]
  apply Contracts.apex B q
  · apply free_apex
    intro i j h
    rcases Set.mem_insert_iff.mp h with h | h
    · have he : i = B.x ∧ j = p := by
        cases ha : B.axis <;> simp [ha, pair] at h <;> tauto
      exact ⟨he.2 ▸ hpq,fun _ => .inl he.1⟩
    · exact ⟨(clear i j h).1,fun hi => .inr ((clear i j h).2 hi)⟩
  · rw [Set.image_insert_eq]
    exact .corner B p _ (free_corner (fun i j h => (clear i j h).2) fresh) sm

/-- The formal one-entry case. -/
theorem single (a p : ℕ) : Reduces {(a,p)} := by
  rw [Reduces, Set.image_singleton]
  exact .segment _

/-- One contraction of the two-page polygon leaves the boundary of a triangle. -/
theorem square (a b p q : ℕ) (hab : a ≠ b) (hpq : p ≠ q) :
    Reduces {(a,p),(a,q),(b,q),(b,p)} := by
  let B : Base := ⟨true,a,b,hab,false⟩
  rw [Reduces, Set.insert_comm, Set.insert_comm (a,p), Set.image_insert_eq,
    Set.image_insert_eq]
  apply Contracts.apex B q
  · apply free_apex
    intro i j h
    simp only [B, pair, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨hpq,fun _ => .inl rfl⟩
    · exact ⟨hpq,fun _ => .inr rfl⟩
  · rw [Set.image_insert_eq, Set.image_singleton]
    exact .triangle B p

/-- A vacant arc in either factor gives the two free triangles. -/
theorem collapse {a b p q : ℕ} {E : Set (ℕ × ℕ)} (hab : a ≠ b) (hpq : p ≠ q)
    (clean : ∀ x y, (x,y) ∈ E → x ≠ a ∧ y ≠ q) (fresh : (b,p) ∉ E)
    (gap : (∀ x y, (x,y) ∈ E → ¬ turn a x b) ∨
      (∀ x y, (x,y) ∈ E → ¬ turn b x a) ∨ (∀ x y, (x,y) ∈ E → ¬ turn p y q))
    (sm : Reduces (insert (b,p) E)) :
    Reduces (insert (a,p) (insert (a,q) (insert (b,q) E))) := by
  rcases gap with h|h|h
  · apply double ⟨true,a,b,hab,false⟩ (E := E) hpq _ fresh sm
    intro i j he
    refine ⟨(clean i j he).2,fun hi => ?_⟩
    exact (((at_mark _ _).mp hi).resolve_left (clean i j he).1).resolve_right (h i j he)
  · apply double ⟨true,a,b,hab,true⟩ (E := E) hpq _ fresh sm
    intro i j he
    refine ⟨(clean i j he).2,fun hi => ?_⟩
    exact (((at_mark _ _).mp hi).resolve_left (clean i j he).1).resolve_right (h i j he)
  · rw [Set.insert_comm, Set.insert_comm (a,p), Set.insert_comm]
    apply double ⟨false,q,p,hpq.symm,true⟩ (E := E) hab.symm _ fresh sm
    intro i j he
    refine ⟨(clean j i he).1,fun hi => ?_⟩
    exact (((at_mark _ _).mp hi).resolve_left (clean j i he).2).resolve_right (h j i he)

end PetalTriangle
