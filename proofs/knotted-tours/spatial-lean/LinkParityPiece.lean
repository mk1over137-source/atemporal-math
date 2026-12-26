/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LinkParity
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Order.IntermediateValue

/-! # Crossing parity of two straight pieces in a projection

A piece is a spatial segment with strictly increasing first coordinate.
Above and below refer to depth, the third coordinate. The count tests for
a genuine crossing of the planar projections with a strict depth comparison.
-/

namespace LinkParity

noncomputable section

/-- Spatial vertex in coordinates adapted to the projection. -/
structure Vertex where
  /-- First projection coordinate. -/
  x : ℝ
  /-- Second projection coordinate. -/
  y : ℝ
  /-- Depth. -/
  z : ℝ

/-- A segment given as a graph over its horizontal extent. -/
structure Piece where
  /-- Left endpoint coordinate. -/
  l : ℝ
  /-- Right endpoint coordinate. -/
  r : ℝ
  /-- Positive width. -/
  lt : l < r
  /-- Slope in projection. -/
  m : ℝ
  /-- Vertical intercept. -/
  b : ℝ
  /-- Depth slope. -/
  n : ℝ
  /-- Depth intercept. -/
  c : ℝ

namespace Piece

/-- The point on the supporting line of first coordinate x. -/
def atX (e : Piece) (x : ℝ) : Vertex := ⟨x, e.m * x + e.b, e.n * x + e.c⟩

/-- An endpoint misses the other piece in projection, with no ties in x. -/
def Clear (e f : Piece) (x : ℝ) : Prop :=
  x ≠ f.l ∧ x ≠ f.r ∧ (f.l < x → x < f.r → (e.atX x).y ≠ (f.atX x).y)

/-- Open overlap of the horizontal extents. -/
def overlap (e f : Piece) : Set ℝ := Set.Ioo (max e.l f.l) (min e.r f.r)

/-- The two projections have no endpoint degeneracies and the segments
do not meet in space. -/
def Regular (e f : Piece) : Prop :=
  e.Clear f e.l ∧ e.Clear f e.r ∧ f.Clear e f.l ∧ f.Clear e f.r ∧
    ∀ x ∈ e.overlap f, (e.atX x).y = (f.atX x).y → (e.atX x).z ≠ (f.atX x).z

/-- First piece passes over the second at an interior crossing. -/
def Over (e f : Piece) : Prop :=
  ∃ x ∈ e.overlap f, (e.atX x).y = (f.atX x).y ∧ (f.atX x).z < (e.atX x).z

/-- Directed mod-two crossing number for this pair. -/
def cross (e f : Piece) : ZMod 2 := by
  classical
  exact if e.Over f then 1 else 0

/-- Upward vertical ray from a given point meets the projected segment. -/
def ray (e : Piece) (p : Vertex) : ZMod 2 :=
  if e.l < p.x ∧ p.x < e.r ∧ p.y < (e.atX p.x).y then 1 else 0

/-- The label order is the order of the first coordinates. -/
def before (x y : ℝ) : ZMod 2 := if x < y then 1 else 0

/-- At this x the first projected line is higher in the image. -/
def above (e f : Piece) (x : ℝ) : ZMod 2 :=
  if (f.atX x).y < (e.atX x).y then 1 else 0

variable {e f : Piece}

theorem Regular.symm (h : e.Regular f) : f.Regular e := by
  refine ⟨h.2.2.1,h.2.2.2.1,h.1,h.2.1,?_⟩
  intro x hx heq
  rw [overlap, max_comm, min_comm] at hx
  exact (h.2.2.2.2 x hx heq.symm).symm

theorem slope_ne (h : e.Regular f) {x : ℝ} (hx : x ∈ e.overlap f)
    (heq : (e.atX x).y = (f.atX x).y) : e.m ≠ f.m := by
  rw [overlap, Set.mem_Ioo, max_lt_iff, lt_min_iff] at hx
  intro hm
  simp [atX, hm] at heq
  rcases h.1.1.lt_or_gt with he|he
  · exact h.2.2.1.2.2 he (by linarith [hx.1.2, hx.2.1]) (by simp [atX, hm, heq])
  · exact h.1.2.2 he (by linarith [hx.1.1, hx.2.2]) (by simp [atX, hm, heq])

theorem over_exclusive (h : e.Regular f) (he : e.Over f) : ¬ f.Over e := by
  obtain ⟨x,hx,hx',hz⟩ := he
  rintro ⟨y,_,hy,hy'⟩
  have hh := slope_ne h hx hx'
  have hp : (e.m - f.m) * (x - y) = 0 := by
    simp only [atX] at hx' hy
    linarith
  have : x = y := sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hh))
  subst y
  exact (not_lt_of_ge hz.le) hy'

theorem sign_change (h : e.Regular f) {x u v : ℝ} (hx : x ∈ e.overlap f)
    (hl : u < x) (hr : x < v)
    (hx' : (e.atX x).y = (f.atX x).y) :
    e.above f u + e.above f v = 1 := by
  have hn := slope_ne h hx hx'
  simp only [atX] at hx'
  unfold above
  rcases hn.lt_or_gt with hm|hm
  · rw [ite_eq_left, ite_eq_right]
    · simp
    · simp only [atX]; nlinarith
    · simp only [atX]; nlinarith
  · rw [ite_eq_right, ite_eq_left]
    · simp
    · simp only [atX]; nlinarith
    · simp only [atX]; nlinarith


theorem end_clear (h : e.Regular f) (hsep : max e.l f.l < min e.r f.r) :
    (e.atX (max e.l f.l)).y ≠ (f.atX (max e.l f.l)).y ∧
    (e.atX (min e.r f.r)).y ≠ (f.atX (min e.r f.r)).y := by
  rw [max_lt_iff, lt_min_iff, lt_min_iff] at hsep
  constructor
  · rcases h.1.1.lt_or_gt with l|l
    · rw [max_eq_right l.le]
      exact (h.2.2.1.2.2 l hsep.2.1).symm
    · rw [max_eq_left l.le]
      exact h.1.2.2 l hsep.1.2
  · rcases h.2.1.2.1.lt_or_gt with r|r
    · rw [min_eq_left r.le]
      exact h.2.1.2.2 hsep.2.1 r
    · rw [min_eq_right r.le]
      exact (h.2.2.2.1.2.2 hsep.1.2 r).symm

theorem no_change {u v : ℝ} (huv : u ≤ v)
    (h₁ : (e.atX u).y ≠ (f.atX u).y) (h₂ : (e.atX v).y ≠ (f.atX v).y)
    (no : (0 : ℝ) ∉ (fun t => (e.atX t).y - (f.atX t).y) '' Set.Ioo u v) :
    0 = e.above f u + e.above f v := by
  have hc : Continuous (fun t => (e.atX t).y - (f.atX t).y) := by unfold atX; fun_prop
  unfold above
  split_ifs with hl hr hr
  · exact (CharTwo.add_self_eq_zero 1).symm
  · exact (no (intermediate_value_Ioo' huv hc.continuousOn
      ⟨sub_neg.mpr (lt_of_le_of_ne (le_of_not_gt hr) h₂), sub_pos.mpr hl⟩)).elim
  · exact (no (intermediate_value_Ioo huv hc.continuousOn
      ⟨sub_neg.mpr (lt_of_le_of_ne (le_of_not_gt hl) h₁), sub_pos.mpr hr⟩)).elim
  · simp


theorem crossing_sum (h : e.Regular f) (hsep : max e.l f.l < min e.r f.r) :
    e.cross f + f.cross e = e.above f (max e.l f.l) + e.above f (min e.r f.r) := by
  unfold cross
  by_cases he : e.Over f
  · rw [ite_eq_left he, ite_eq_right (over_exclusive h he), add_zero]
    obtain ⟨x,hx,hx',_⟩ := he
    exact (sign_change h hx hx.1 hx.2 hx').symm
  rw [ite_eq_right he, zero_add]
  by_cases hf : f.Over e
  · rw [ite_eq_left hf]
    obtain ⟨x,hx,hx',_⟩ := hf
    rw [overlap, max_comm, min_comm] at hx
    exact (sign_change h hx hx.1 hx.2 hx'.symm).symm
  have no : (0 : ℝ) ∉ (fun t => (e.atX t).y - (f.atX t).y) '' e.overlap f := by
    rintro ⟨x,hx,eq⟩
    have hxy := sub_eq_zero.mp eq
    rcases (h.2.2.2.2 x hx hxy).lt_or_gt with hz|hz
    · rw [overlap, max_comm, min_comm] at hx
      exact hf ⟨x,hx,hxy.symm,hz⟩
    · exact he ⟨x,hx,hxy,hz⟩
  rw [ite_eq_right hf]
  exact no_change hsep.le (end_clear h hsep).1 (end_clear h hsep).2 no

/-- Retain this value exactly when the argument belongs to the open horizontal extent. -/
def select (f : Piece) (x : ℝ) (F : ℝ → ZMod 2) : ZMod 2 :=
  if f.l < x ∧ x < f.r then F x else 0

theorem endpoints (e f : Piece) (hl : e.l ≠ f.l) (hr : e.r ≠ f.r)
    (F : ℝ → ZMod 2) :
    (if max e.l f.l < min e.r f.r then F (max e.l f.l) + F (min e.r f.r) else 0) =
      select f e.l F + select f e.r F + select e f.l F + select e f.r F := by
  have he := e.lt
  have hf := f.lt
  unfold select
  rcases hl.lt_or_gt with hl|hl <;> rcases hr.lt_or_gt with hr|hr
  · rw [max_eq_right hl.le, min_eq_left hr.le]
    grind
  · rw [max_eq_right hl.le, min_eq_right hr.le]
    grind
  · rw [max_eq_left hl.le, min_eq_left hr.le]
    grind
  · rw [max_eq_left hl.le, min_eq_right hr.le]
    grind

private theorem left_select {x : ℝ} (h : e.Clear f x) :
    select f x (above e f) = before x f.l + before x f.r + f.ray (e.atX x) := by
  obtain ⟨hl,hr,hp⟩ := h
  have := f.lt
  unfold select above before ray
  change _ = _ + _ + (if f.l < x ∧ x < f.r ∧
    (e.atX x).y < (f.atX x).y then 1 else 0)
  grind

private theorem right_select (e f : Piece) (x : ℝ) :
    select e x (above e f) = e.ray (f.atX x) := by
  unfold select above ray
  change _ = (if e.l < x ∧ x < e.r ∧
    (f.atX x).y < (e.atX x).y then 1 else 0)
  grind

theorem no_overlap (e f : Piece) (h : ¬ max e.l f.l < min e.r f.r) :
    e.cross f = 0 := by
  unfold cross
  apply ite_eq_right
  rintro ⟨_,⟨hx,hy⟩,_⟩
  exact h (hx.trans hy)

/-- The unsigned crossing count equals the endpoint order term plus the
four endpoint ray tests. -/
theorem Regular.local_rule (h : e.Regular f) :
    e.cross f + f.cross e =
      before e.l f.l + before e.l f.r + before e.r f.l + before e.r f.r +
      e.ray (f.atX f.l) + e.ray (f.atX f.r) + f.ray (e.atX e.l) + f.ray (e.atX e.r) := by
  have eq := endpoints e f h.1.1 h.2.1.2.1 (above e f)
  rw [left_select h.1, left_select h.2.1, right_select, right_select] at eq
  split at eq
  · rw [crossing_sum h (by assumption), eq]
    ac_rfl
  · next he =>
    rw [no_overlap e f he, no_overlap f e (by rwa [max_comm, min_comm]), zero_add, eq]
    ac_rfl

end Piece
end
end LinkParity

