/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LinkSignedFrame

/-! # Spatial chains and simultaneous orientations in all good projections

The same signed traversal in space determines an oriented chain in every
projection. This matters for routes that contain a loop, since changing
the loop orientation would change its integer evaluation.
-/

open LinkParity PlaneNull EightTrials

namespace LinkOriented

noncomputable section

/-- A choice of traversal for the given list of spatial segments. -/
inductive Carries : List Side → Point → Point → Chain → Prop
  | nil (p : Point) : Carries [] p p 0
  | cons (e : Side) {es : List Side} {q : Point} {T : Chain} (h : Carries es e.q q T) :
      Carries (e :: es) e.p q (Pi.evalAddMonoidHom _ e + T)
  | reverse {es : List Side} {p q : Point} {T : Chain} (h : Carries es p q T) :
      Carries es q p (-T)

variable {es : List Side} {p q : Point} {T : Chain}

theorem carries_of_route (h : Route es p q) : ∃ T, Carries es p q T := by
  induction h with
  | nil p => exact ⟨_,.nil p⟩
  | cons e _ ih => obtain ⟨_,h⟩ := ih; exact ⟨_,.cons e h⟩
  | reverse _ ih => obtain ⟨_,h⟩ := ih; exact ⟨_,.reverse h⟩

theorem Carries.support (h : Carries es p q T) : Supported T {e | e ∈ es} := by
  intro u v huv
  induction h with
  | nil => rfl
  | reverse _ ih => simp [ih huv]
  | cons e _ ih =>
    simp [ih (fun t ht => huv t (List.mem_cons_of_mem e ht)),huv e List.mem_cons_self]

theorem Carries.boundary (h : Carries es p q T) (P : Point → ℤ) :
    T (fun e => P e.p - P e.q) = P p - P q := by
  induction h with
  | nil => simp
  | reverse _ ih => rw [AddMonoidHom.neg_apply,ih,neg_sub]
  | cons e _ ih => simp [ih]

theorem Carries.closed (h : Carries es p p T) : Cycle T :=
  fun P => (h.boundary P).trans (sub_self _)

variable {F : Frame} {S : Set Point}

private theorem prepend {e : Side} {xs : List Piece} {b : Vertex} (h : F.Good S)
    (he : e.On S) (ht : Orients xs (vertex (F.apply e.q)) b (project F T)) :
    Orients (F.render e :: xs) (vertex (F.apply e.p)) b
      (project F (Pi.evalAddMonoidHom _ e + T)) := by
  have hn := h.1.ne he.1 he.2 e.ne
  have ep : (F.render e).atX (F.X e.p) = vertex (F.apply e.p) := by
    rw [Frame.displayed h he]
    exact (endpoints hn).1
  have eq : (F.render e).atX (F.X e.q) = vertex (F.apply e.q) := by
    rw [Frame.displayed h he]
    exact (endpoints hn).2
  have el : (F.render e).l = min (F.X e.p) (F.X e.q) := by rw [Frame.displayed h he]; rfl
  have er : (F.render e).r = max (F.X e.p) (F.X e.q) := by rw [Frame.displayed h he]; rfl
  rcases hn.lt_or_gt with ho|ho
  · rw [min_eq_left ho.le] at el
    rw [max_eq_right ho.le] at er
    have heq : project F (Pi.evalAddMonoidHom _ e + T) =
        Pi.evalAddMonoidHom _ (F.render e) + project F T := by
      ext g
      simp [project_apply,direction,ho]
    rw [heq,← ep,← el]
    exact .left _ (by rw [er,eq]; exact ht)
  rw [min_eq_right ho.le] at el
  rw [max_eq_left ho.le] at er
  have heq : project F (Pi.evalAddMonoidHom _ e + T) =
      project F T - Pi.evalAddMonoidHom _ (F.render e) := by
    ext g
    simp [project_apply,direction,not_lt_of_ge ho.le,sub_eq_add_neg,add_comm]
  rw [heq,← ep,← er]
  exact .right _ (by rw [el,eq]; exact ht)

theorem Carries.projects (ht : Carries es p q T) (h : F.Good S)
    (he : ∀ e ∈ es, e.On S) :
    Orients (es.map F.render) (vertex (F.apply p)) (vertex (F.apply q)) (project F T) := by
  induction ht with
  | nil p => exact .nil _
  | reverse _ ih => exact .reverse (ih he)
  | cons e _ ih =>
    exact prepend h (he _ List.mem_cons_self)
      (ih fun t ht => he _ (List.mem_cons_of_mem _ ht))

variable {n : ℕ}

/-- A fixed traversal in space on each edge, with the opposite traversal
on the reverse edge. -/
structure Drawing (v : Fin n → Point) (g : Finset (Fin n) → List Side)
    (J : Fin n → Fin n → Chain) : Prop where
  reverse : ∀ i j, J i j = -J j i
  carries : ∀ i j, i ≠ j → Carries (g {i,j}) (v i) (v j) (J i j)

variable {v : Fin n → Point} {g : Finset (Fin n) → List Side}
    {J : Fin n → Fin n → Chain}

theorem drawing_exists (hp : ∀ i j, i ≠ j → Route (g {i,j}) (v i) (v j)) :
    ∃ J, Drawing v g J := by
  have H (i j : Fin n) : ∃ T, i < j → Carries (g {i,j}) (v i) (v j) T := by
    by_cases h : i < j
    · obtain ⟨T,ht⟩ := carries_of_route (hp i j h.ne)
      exact ⟨T,fun _ => ht⟩
    exact ⟨0,fun ht => (h ht).elim⟩
  choose J hJ using H
  refine ⟨fun i j => if i < j then J i j else if j < i then -J j i else 0,?_,?_⟩
  · intro i j
    split_ifs <;> simp_all
    omega
  intro i j h
  rcases h.lt_or_gt with hi|hj
  · rw [ite_eq_left hi]
    exact hJ i j hi
  rw [ite_eq_right (not_lt.mpr hj.le),ite_eq_left hj,Finset.pair_comm i j]
  exact .reverse (hJ j i hj)

/-- Apply one projection to the entire directed drawing. -/
def projectDrawing (F : Frame) (J : Fin n → Fin n → Chain) (i j : Fin n) := project F (J i j)

theorem Drawing.realizes (hj : Drawing v g J) (h : F.Good S)
    (he : ∀ t, ∀ e ∈ g t, e.On S)
    (hd : ∀ i j k l, [i,j,k,l].Nodup → ∀ e ∈ g {i,j}, ∀ f ∈ g {k,l},
      Disjoint e.image f.image) :
    Realizes v g F (projectDrawing F J) := by
  refine ⟨fun t e hm => h.1.ne (he t e hm).1 (he t e hm).2 e.ne,
    fun i j k l hn e ha f hb => Frame.regular_pair h (he _ _ ha) (he _ _ hb)
      (hd i j k l hn _ ha _ hb),?_,fun i j hn => (hj.carries i j hn).projects h (he _)⟩
  intro i j
  unfold projectDrawing
  rw [hj.reverse i j]
  rfl

end
end LinkOriented
