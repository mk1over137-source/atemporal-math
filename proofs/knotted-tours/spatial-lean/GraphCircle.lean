/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import GraphPolygon
import GraphHat
import AmbientEmbedCircle

/-! # Straight Hamiltonian tours are embedded circles

The hat of the first vertex of a half-open edge is positive on that edge.
If two half-open edges intersect, each initial vertex must therefore occur on
the other edge. Three or more tour positions rule out reversed endpoints. -/

namespace StraightTour

open PlaneNull PolygonMotion Topology

variable {n : ℕ} [NeZero n] {x : Fin n → Point} (ω : Equiv.Perm (Fin n))

private theorem step_ne (hn : 3 ≤ n) (i : Fin n) : ω i ≠ ω (i+1) := by
  intro h
  have he := congrArg Fin.val (add_eq_left.mp (ω.injective h).symm)
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega), Fin.val_zero] at he
  exact Nat.one_ne_zero he

private theorem twice_ne (hn : 3 ≤ n) (i : Fin n) : i+1+1 ≠ i := by
  rw [add_assoc, Ne, add_eq_left]
  intro h
  have h' := congrArg Fin.val h
  rw [Fin.val_add_eq_ite, Fin.val_one', Nat.mod_eq_of_lt (by omega), Fin.val_zero] at h'
  split at h' <;> omega

private noncomputable def tourArcs (x : Fin n → Point) (ω : Equiv.Perm (Fin n)) :
    C(Fin n × unitInterval, Point) where
  toFun p := seg (x (ω p.1)) (x (ω (p.1+1))) p.2.val
  continuous_toFun := by
    apply continuous_prod_of_discrete_left.mpr
    intro i
    change Continuous (fun s : unitInterval => seg (x (ω i)) (x (ω (i+1))) s.val)
    unfold seg
    fun_prop

private theorem arc_start (hn : 3 ≤ n) (hx : Embedded x)
    {i j : Fin n} {s t : unitInterval} (hs : s.val < 1)
    (he : tourArcs x ω (i,s) = tourArcs x ω (j,t)) :
    i = j ∨ i = j+1 := by
  obtain ⟨_,g,_,hg⟩ := hat (by omega) hx (ω i)
  have hh := congrArg g he
  change g (seg (x (ω i)) (x (ω (i+1))) s.val) =
    g (seg (x (ω j)) (x (ω (j+1))) t.val) at hh
  rw [hg _ _ (step_ne ω hn i) _ s.property, hg _ _ (step_ne ω hn j) _ t.property,
    ite_eq_left rfl, ite_eq_right (step_ne ω hn i), add_zero] at hh
  by_contra! h
  rw [ite_eq_right (ω.injective.ne h.1), ite_eq_right (ω.injective.ne h.2), add_zero] at hh
  exact (sub_pos.mpr hs).ne' hh

private theorem arcs_injective (hn : 3 ≤ n) (hx : Embedded x)
    (p q : Fin n × unitInterval) (hp : p.2.val < 1) (hq : q.2.val < 1)
    (he : tourArcs x ω p = tourArcs x ω q) : p = q := by
  obtain ⟨i,s⟩ := p
  obtain ⟨j,t⟩ := q
  have hij : i = j := by
    rcases arc_start ω hn hx hp he with h|h
    · exact h
    rcases arc_start ω hn hx hq he.symm with h'|h'
    · exact h'.symm
    rw [h'] at h
    exact (twice_ne hn i h.symm).elim
  subst j
  obtain ⟨_,g,_,hg⟩ := hat (by omega) hx (ω i)
  have hh := congrArg g he
  change g (seg (x (ω i)) (x (ω (i+1))) s.val) =
    g (seg (x (ω i)) (x (ω (i+1))) t.val) at hh
  simp only [hg _ _ (step_ne ω hn i) _ s.property,hg _ _ (step_ne ω hn i) _ t.property,
    ite_true,ite_eq_right (step_ne ω hn i),add_zero] at hh
  have hst : s.val = t.val := by linarith
  exact Prod.ext rfl (Subtype.ext hst)

private theorem arcs_range (x : Fin n → Point) :
    Set.range (tourArcs x ω) = polygon x ω := by
  ext z
  constructor
  · rintro ⟨⟨i,s⟩,rfl⟩
    apply Set.mem_iUnion.mpr
    refine ⟨i,?_⟩
    rw [segment_eq_image']
    exact ⟨s.val,s.property,rfl⟩
  · intro hz
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
    rw [segment_eq_image'] at hi
    obtain ⟨s,hs,rfl⟩ := hi
    exact ⟨(i,⟨s,hs⟩),rfl⟩

/-- Every Hamiltonian tour of a straight embedded complete graph on at
least three vertices has an embedded circle as its polygonal image. -/
theorem polygon_embedding (hn : 3 ≤ n) (hx : Embedded x) (ω : Equiv.Perm (Fin n)) :
    ∃ g : Circle → Point, IsEmbedding g ∧ Set.range g = polygon x ω := by
  cases n with
  | zero => omega
  | succ m =>
    rw [← arcs_range ω x]
    refine PetalAmbient.circle_of_arcs ?_ (arcs_injective ω hn hx)
    intro i
    simp [tourArcs,seg]

end StraightTour
