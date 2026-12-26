/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LinkParityFrame

/-! # From disjoint polygonal edges to projected pieces

The source geometry uses closed Euclidean segments. The only separation
hypothesis is that the segments of two independent edges do not meet.
-/

namespace LinkParity

open PlaneNull TriangleRank

noncomputable section

/-- One nondegenerate spatial segment. -/
structure Side where
  /-- Start point. -/
  p : Point
  /-- End point. -/
  q : Point
  /-- Nondegeneracy. -/
  ne : p ≠ q

/-- Set of points on a spatial side. -/
def Side.image (e : Side) : Set Point := segment ℝ e.p e.q

/-- Both ends of a side belong to the vertex set. -/
def Side.On (e : Side) (S : Set Point) : Prop := e.p ∈ S ∧ e.q ∈ S

namespace Frame

/-- Only used for projections separating the endpoints. -/
def render (F : Frame) (e : Side) : Piece :=
  if h : F.X e.p ≠ F.X e.q then piece (F.apply e.p,F.apply e.q) h
  else ⟨0,1,zero_lt_one,0,0,0,0⟩

variable {F : Frame} {S : Set Point} {e f : Side}

theorem displayed (h : F.Good S) (he : e.On S) :
    F.render e = piece (F.apply e.p,F.apply e.q) (h.1.ne he.1 he.2 e.ne) := by
  rw [render, dite_eq_left (h.1.ne he.1 he.2 e.ne)]

private theorem internal {a b t : ℝ} (h : a ≠ b) (ht : min a b ≤ t) (ht' : t ≤ max a b) :
    (t-a)/(b-a) ∈ Set.Icc (0 : ℝ) 1 := by
  rcases h.lt_or_gt with ha|ha
  · rw [min_eq_left ha.le] at ht
    rw [max_eq_right ha.le] at ht'
    exact ⟨div_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr ha.le),
      div_le_one_of_le₀ (by linarith) (sub_nonneg.mpr ha.le)⟩
  · rw [min_eq_right ha.le] at ht
    rw [max_eq_left ha.le] at ht'
    exact ⟨div_nonneg_of_nonpos (sub_nonpos.mpr ht') (sub_nonpos.mpr ha.le),
      div_le_one_of_ge (by linarith) (sub_nonpos.mpr ha.le)⟩

theorem recover (h : F.Good S) (he : e.On S) (t : ℝ)
    (hl : (F.render e).l ≤ t) (hr : t ≤ (F.render e).r) :
    ∃ w ∈ e.image, vertex (F.apply w) = (F.render e).atX t := by
  rw [displayed h he] at hl hr ⊢
  have hn := h.1.ne he.1 he.2 e.ne
  refine ⟨AffineMap.lineMap e.p e.q ((t - F.X e.p)/(F.X e.q - F.X e.p)),?_,?_⟩
  · rw [Side.image, segment_eq_image_lineMap]
    exact ⟨_, internal hn hl hr, rfl⟩
  · rw [F.line]
    exact piece_line _ _

private theorem clear (h : F.Good S) (he : e.On S) (hf : f.On S)
    (hd : Disjoint e.image f.image) {t : ℝ} (ht : t = (F.render e).l ∨ t = (F.render e).r) :
    (F.render e).Clear (F.render f) t := by
  obtain ⟨r,hr,hin,hrx,hry⟩ :
      ∃ r ∈ S, r ∈ e.image ∧ F.X r = t ∧ (F.render e).atX t = vertex (F.apply r) := by
    rw [displayed h he] at ht ⊢
    change t = min (F.X e.p) (F.X e.q) ∨ t = max (F.X e.p) (F.X e.q) at ht
    rcases show t = F.X e.p ∨ t = F.X e.q by grind with rfl|rfl
    · exact ⟨e.p,he.1,left_mem_segment ℝ _ _,rfl,(endpoints _).1⟩
    · exact ⟨e.q,he.2,right_mem_segment ℝ _ _,rfl,(endpoints _).2⟩
  have hl : t ≠ F.X f.p := by
    rw [← hrx]
    exact h.1.ne hr hf.1 fun eq => Set.disjoint_left.mp hd hin
      (eq.symm ▸ left_mem_segment ℝ f.p f.q)
  have hu : t ≠ F.X f.q := by
    rw [← hrx]
    exact h.1.ne hr hf.2 fun eq => Set.disjoint_left.mp hd hin
      (eq.symm ▸ right_mem_segment ℝ f.p f.q)
  refine ⟨?_,?_,?_⟩
  · rw [displayed h hf]
    change t ≠ min (F.X f.p) (F.X f.q)
    grind
  · rw [displayed h hf]
    change t ≠ max (F.X f.p) (F.X f.q)
    grind
  intro h₁ h₂ hy
  obtain ⟨w,hw,hw'⟩ := recover h hf t h₁.le h₂.le
  have hxw : F.X w = t := congrArg Vertex.x hw'
  rw [hry, ← hw'] at hy
  have eq := h.2 _ hf.1 _ hf.2 f.ne r hr w hw (hxw.trans hrx.symm) hy.symm
  exact Set.disjoint_left.mp hd hin (eq ▸ hw)

theorem regular_pair (h : F.Good S) (he : e.On S) (hf : f.On S)
    (hd : Disjoint e.image f.image) : (F.render e).Regular (F.render f) := by
  refine ⟨clear h he hf hd (.inl rfl), clear h he hf hd (.inr rfl),
    clear h hf he hd.symm (.inl rfl), clear h hf he hd.symm (.inr rfl),?_⟩
  intro t ht hy hz
  rw [Piece.overlap, Set.mem_Ioo, max_lt_iff, lt_min_iff] at ht
  obtain ⟨u,hu,eu⟩ := recover h he t ht.1.1.le ht.2.1.le
  obtain ⟨v,hv,ev⟩ := recover h hf t ht.1.2.le ht.2.2.le
  have hEq : u = v := by
    apply F.injective
    apply vertex_injective
    rw [eu,ev]
    exact Vertex.mk.injEq .. |>.mpr ⟨rfl,hy,hz⟩
  exact Set.disjoint_left.mp hd hu (hEq.symm ▸ hv)

end Frame

/-- Side lists denote chains. Reversal changes the traversal, keeping the
same summands in the crossing count. -/
inductive Route : List Side → Point → Point → Prop
  | nil (p : Point) : Route [] p p
  | cons (e : Side) {es : List Side} {q : Point} (h : Route es e.q q) :
      Route (e :: es) e.p q
  | reverse {es : List Side} {p q : Point} (h : Route es p q) : Route es q p

private theorem prepend {e : Side} {F : Frame} {S : Set Point}
    (h : F.Good S) (he : e.On S) {g : List Piece} {v : Vertex}
    (hTail : Joins g (vertex (F.apply e.q)) v) :
    Joins (F.render e :: g) (vertex (F.apply e.p)) v := by
  have hh := h.1.ne he.1 he.2 e.ne
  let f := piece (F.apply e.p,F.apply e.q) hh
  rw [Frame.displayed h he, ← (endpoints hh).1]
  rw [← (endpoints hh).2] at hTail
  rcases hh.lt_or_gt with hl|hl
  · have hl' : f.l = F.X e.p := min_eq_left hl.le
    have hr' : f.r = F.X e.q := max_eq_right hl.le
    have hu : Joins (f :: g) (f.atX f.l) v := .left f (by rw [hr']; exact hTail)
    rw [hl'] at hu
    exact hu
  · have hl' : f.l = F.X e.q := min_eq_right hl.le
    have hr' : f.r = F.X e.p := max_eq_left hl.le
    have hu : Joins (f :: g) (f.atX f.r) v := .right f (by rw [hl']; exact hTail)
    rw [hr'] at hu
    exact hu

theorem Route.project {es : List Side} {p q : Point} {F : Frame} {S : Set Point}
    (h : F.Good S) (hr : Route es p q) (hs : ∀ e ∈ es, e.On S) :
    Joins (es.map F.render) (vertex (F.apply p)) (vertex (F.apply q)) := by
  induction hr with
  | nil => exact .nil _
  | reverse _ ih => exact .reverse (ih hs)
  | cons e _ ih =>
    exact prepend h (hs e List.mem_cons_self) (ih fun f hf => hs f (List.mem_cons_of_mem _ hf))

variable {α : Type*} [Fintype α]

/-- All the corners and graph vertices comprise a finite set. -/
private theorem corners (v : α → Point) (g : Finset α → List Side) :
    ∃ S : Set Point, S.Finite ∧ (∀ i, v i ∈ S) ∧ ∀ T, ∀ e ∈ g T, e.On S := by
  let E := ⋃ T, {e | e ∈ g T}
  have hE : E.Finite := Set.finite_iUnion fun T => (g T).finite_toSet
  refine ⟨Set.range v ∪ (Side.p '' E ∪ Side.q '' E),
    (Set.finite_range _).union ((hE.image _).union (hE.image _)),
    fun i => .inl (Set.mem_range_self _),?_⟩
  intro T e he
  have h : e ∈ E := Set.mem_iUnion.mpr ⟨T, he⟩
  exact ⟨.inr (.inl ⟨e,h,rfl⟩), .inr (.inr ⟨e,h,rfl⟩)⟩

variable [DecidableEq α]

/-- Mod-two linking by counting overcrossings in the chosen coordinates. -/
def spatialLink (F : Frame) (g : Finset α → List Side) : Link α :=
  link fun T U => crossings ((g T).map F.render) ((g U).map F.render)

/-- Every finite complete spatial graph with polygonal edges and disjoint
independent edges admits a regular coordinate projection. In those coordinates
the mod-two linking table satisfies both face identities and Conway–Gordon
parity, and consequently the claimed rank bound. -/
theorem spatial_rank_bound (v : α → Point) (g : Finset α → List Side)
    (hv : Function.Injective v)
    (hp : ∀ i j, i ≠ j → Route (g {i,j}) (v i) (v j))
    (hd : ∀ i j k l, [i,j,k,l].Nodup → ∀ e ∈ g {i,j}, ∀ f ∈ g {k,l},
      Disjoint e.image f.image) :
    ∃ F : Frame, (∀ T, ∀ e ∈ g T, F.X e.p ≠ F.X e.q) ∧
      (∀ i j k l, [i,j,k,l].Nodup → ∀ e ∈ g {i,j}, ∀ f ∈ g {k,l},
        (F.render e).Regular (F.render f)) ∧
      Tetra (spatialLink F g) ∧ Tetra (flip (spatialLink F g)) ∧ Parity (spatialLink F g) ∧
      Fintype.card α ≤ 12 * linkRank (spatialLink F g) + 8 := by
  obtain ⟨S,hS,hs,he⟩ := corners v g
  obtain ⟨F,hF⟩ := Frame.exists_good _ hS
  have hr i j k l (h : [i,j,k,l].Nodup) e (h₁ : e ∈ g {i,j}) f (h₂ : f ∈ g {k,l}) :=
    Frame.regular_pair hF (he _ e h₁) (he _ f h₂) (hd i j k l h e h₁ f h₂)
  have hx : Function.Injective (fun i => F.X (v i)) :=
    fun i j h => hv (hF.1 (hs i) (hs j) h)
  have h := projected_diagram (fun i => vertex (F.apply (v i))) (fun T => (g T).map F.render)
    hx (fun i j hij => (hp i j hij).project hF (he _)) (by
      intro i j k l hn e' h₁ f' h₂
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp h₁
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h₂
      exact hr i j k l hn e he f hf)
  exact ⟨F,fun T e hm => hF.1.ne (he T e hm).1 (he T e hm).2 e.ne,
    hr,tetra _,tetra_flip _,h.parity,h.rank_bound⟩

end
end LinkParity
