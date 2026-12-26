/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed the Lean proof.
-/
import PetalProbability
import PetalTriangle

/-! # The polygon of a petal word in the join of two circles

Traversal labels alternate between binding vertices and pages. After
removing a label, the only new edge runs from its predecessor's page to
its successor's binding vertex. The short gap certified by a generalized
destabilization allows this replacement across two triangular faces.
-/

namespace PetalGrid

open Finset PetalCyclic PetalArc

variable {m n : ℕ} {S : Finset (Fin (m+1))} {a b p x y : Fin (m+1)}
    {r q : Fin (m+1) → ℕ}

/-- Ranks of the pages in their circular order, even labels then odd ones. -/
def page (i : Fin (2*n+1)) : ℕ :=
  if i.val % 2 = 0 then i.val / 2 else n+1+i.val/2

theorem page_injective (n : ℕ) : Function.Injective (page (n := n)) := by
  intro x y h
  unfold page at h
  split_ifs at h <;> omega

private theorem page_le (i : Fin (2*n+1)) : page i ≤ 2*n := by
  unfold page
  split <;> omega

private theorem consecutive (h : Next univ x y) :
    y.val = x.val+1 ∨ (x.val = m ∧ y.val = 0) := by
  have hn := h.2.2.1
  by_cases hx : x.val = m
  · have he := h.2.2.2 0 (mem_univ _)
    simp only [turn, Fin.val_zero] at he
    omega
  · have he := h.2.2.2 ⟨x.val+1,by omega⟩ (mem_univ _)
    simp only [turn] at he
    omega

/-- A relation on pages certifies genuine directed empty intervals. -/
def Valid (S : Finset (Fin (m+1))) (q : Fin (m+1) → ℕ)
    (P : Fin (m+1) → Fin (m+1) → Prop) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, P i j → ∀ z ∈ S, ¬turn (q i) (q z) (q j)

theorem page_valid (n : ℕ) : Valid univ (page (n := n)) (Star univ) := by
  rintro x _ y _ ⟨z,h₁,h₂⟩ u _ hu
  have hy := consecutive h₁
  have hz := consecutive h₂
  have hb := page_le u
  have he : page y = page x+1 ∨ (page x = 2*n ∧ page y = 0) := by
    unfold page
    split_ifs <;> omega
  unfold turn at hu
  omega

private theorem valid_erase {P : Fin (m+1) → Fin (m+1) → Prop}
    (hq : Function.Injective q) (v : Valid S q P) (ha : a ∈ S) :
    Valid (S.erase a) q (bypass P a) := by
  intro i hi j hj h z hz
  obtain ⟨ni,mi⟩ := mem_erase.mp hi
  obtain ⟨nj,mj⟩ := mem_erase.mp hj
  obtain ⟨nz,mz⟩ := mem_erase.mp hz
  rcases h with h | ⟨h,g⟩
  · exact v i mi j mj h z mz
  · have h₁ := v i mi a ha h z mz
    have h₂ := v a ha j mj g z mz
    have hn := hq.ne nz
    have hi' := hq.ne ni
    have hj' := hq.ne nj
    unfold turn at *
    omega

theorem succ_unique (h : Next S a x) (g : Next S a y) : x = y := by
  have h₁ := h.2.2.2 _ g.2.1
  have h₂ := g.2.2.2 _ h.2.1
  have hx := h.2.2.1
  have hy := g.2.2.1
  unfold turn at *
  omega

private theorem succ_exists (h : Next S p a) : ∃ b, Next S a b := by
  have hn : (S.erase a).Nonempty := ⟨p, mem_erase.mpr ⟨h.2.2.1,h.1⟩⟩
  obtain ⟨b,hb,hmin⟩ := exists_min_image (S.erase a) (fun i => i-a) hn
  obtain ⟨hne,hm⟩ := mem_erase.mp hb
  refine ⟨b,h.2.1,hm,hne.symm,fun z hz ht => ?_⟩
  have hza : z ≠ a := by rintro rfl; unfold turn at ht; omega
  rw [turn_iff_sub hza hne] at ht
  exact (not_lt_of_ge (hmin z (mem_erase.mpr ⟨hza,hz⟩))) ht

/-- A join edge has one endpoint on the binding and one on the page circle. -/
def polygon (r q : Fin (m+1) → ℕ) (S : Finset (Fin (m+1))) : Set (ℕ × ℕ) :=
  {e | ∃ i ∈ S, ∃ j ∈ S, (i = j ∨ Next S j i) ∧ (r i,q j) = e}

private def rest (r q : Fin (m+1) → ℕ) (S : Finset (Fin (m+1))) (a : Fin (m+1)) :=
  {e ∈ polygon r q S | e.1 ≠ r a ∧ e.2 ≠ q a}

private theorem split_old (h : Next S p a) (g : Next S a b) (hr : Function.Injective r)
    (hq : Function.Injective q) :
    polygon r q S =
      insert (r a,q p) (insert (r a,q a) (insert (r b,q a) (rest r q S a))) := by
  ext e
  simp only [Set.mem_insert_iff]
  constructor
  · rintro ⟨i,hi,j,hj,adj,rfl⟩
    by_cases ia : i = a
    · subst i
      rcases adj with eq|hj'
      · exact .inr (.inl (by rw [eq]))
      · exact .inl (by rw [pred_unique h hj'])
    by_cases ja : j = a
    · subst j
      have hi' := adj.resolve_left ia
      exact .inr (.inr (.inl (by rw [succ_unique g hi'])))
    exact .inr (.inr (.inr ⟨⟨i,hi,j,hj,adj,rfl⟩,hr.ne ia,hq.ne ja⟩))
  · rintro (rfl|rfl|rfl|he)
    · exact ⟨a,g.1,p,h.1,.inr h,rfl⟩
    · exact ⟨a,g.1,a,g.1,.inl rfl,rfl⟩
    · exact ⟨b,g.2.1,a,g.1,.inr g,rfl⟩
    · exact he.1

private theorem split_new (h : Next S p a) (g : Next S a b)
    (hr : Function.Injective r) (hq : Function.Injective q) (hs : 3 ≤ S.card) :
    polygon r q (S.erase a) = insert (r b,q p) (rest r q S a) := by
  have hn := next_survives g h hs
  ext e
  rw [Set.mem_insert_iff]
  constructor
  · rintro ⟨i,hi,j,hj,adj,rfl⟩
    obtain ⟨ia,mi⟩ := mem_erase.mp hi
    obtain ⟨ja,mj⟩ := mem_erase.mp hj
    by_cases ha : turn j.val a.val i.val
    · have u : Next S j i ∨ i = j → False := by
        rintro (hh|eq)
        · exact hh.2.2.2 a g.1 ha
        · unfold turn at ha; omega
      have v := adj.resolve_left (fun eq => u (.inr eq))
      have l : Next S j a := by
        refine ⟨mj,g.1,ja,fun z hz ht => ?_⟩
        have ne : z ≠ a := by unfold turn at ht; omega
        exact v.2.2.2 z (mem_erase.mpr ⟨ne,hz⟩) (by unfold turn at *; omega)
      have k : Next S a i := by
        refine ⟨g.1,mi,ia.symm,fun z hz ht => ?_⟩
        have ne : z ≠ a := by unfold turn at ht; omega
        exact v.2.2.2 z (mem_erase.mpr ⟨ne,hz⟩) (by unfold turn at *; omega)
      exact .inl (by rw [pred_unique l h,succ_unique k g])
    · refine .inr ⟨⟨i,mi,j,mj,?_,rfl⟩, hr.ne ia, hq.ne ja⟩
      rcases adj with eq|u
      · exact .inl eq
      · refine .inr ⟨mj,mi,u.2.2.1,fun z hz => ?_⟩
        by_cases e : z = a
        · exact e ▸ ha
        · exact u.2.2.2 z (mem_erase.mpr ⟨e,hz⟩)
  · rintro (rfl|⟨⟨i,hi,j,hj,adj,rfl⟩,hn₁,hn₂⟩)
    · exact ⟨b,hn.2.1,p,hn.1,.inr hn,rfl⟩
    · have mi := mem_erase.mpr (And.intro (ne_of_apply_ne r hn₁) hi)
      have mj := mem_erase.mpr (And.intro (ne_of_apply_ne q hn₂) hj)
      exact ⟨i,mi,j,mj,adj.imp_right fun u => ⟨mj,mi,u.2.2.1,
        fun z hz => u.2.2.2 z (mem_erase.mp hz).2⟩,rfl⟩

private theorem fresh (h : Next S p a) (g : Next S a b) (hr : Function.Injective r)
    (hq : Function.Injective q) (hs : 3 ≤ S.card) : (r b,q p) ∉ rest r q S a := by
  rintro ⟨⟨i,_,j,_,adj,eq⟩,_⟩
  obtain ⟨e,f⟩ := Prod.mk.inj eq
  obtain rfl := hr e
  obtain rfl := hq f
  exact adj.elim (next_survives g h hs).2.2.1.symm
    (fun u => g.2.2.1 (succ_unique h u))

private theorem two_edges (x y : Fin (m+1)) (hne : x ≠ y) :
    Next ({x,y} : Finset _) x y := by
  refine ⟨by simp,by simp,hne,fun z hz => ?_⟩
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl <;> unfold turn <;> omega

private theorem square_edges (r q : Fin (m+1) → ℕ) (hne : x ≠ y) :
    polygon r q {x,y} = {(r x,q y),(r x,q x),(r y,q x),(r y,q y)} := by
  ext e
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i,hi,j,hj,_,rfl⟩
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨x,by simp,y,by simp,.inr (by rw [pair_comm]; exact two_edges _ _ hne.symm),rfl⟩
    · exact ⟨x,by simp,x,by simp,.inl rfl,rfl⟩
    · exact ⟨y,by simp,x,by simp,.inr (two_edges _ _ hne),rfl⟩
    · exact ⟨y,by simp,y,by simp,.inl rfl,rfl⟩

private theorem single_edge (r q : Fin (m+1) → ℕ) (x : Fin (m+1)) :
    polygon r q {x} = {(r x,q x)} := by
  ext e
  simp [polygon, eq_comm]

private theorem binding_gap (hr : Function.Injective r) (g : Next S a b) (q : Fin (m+1) → ℕ)
    (adj : Neighbours r S a b) :
    (∀ x y, (x,y) ∈ rest r q S a → ¬turn (r a) x (r b)) ∨
    (∀ x y, (x,y) ∈ rest r q S a → ¬turn (r b) x (r a)) := by
  have aux (u v : Fin (m+1)) (hu : u = a ∨ v = a) (hv : u = b ∨ v = b)
      (h : ∀ i ∈ cut S a b, ¬turn (r u) (r i) (r v)) :
      ∀ x y, (x,y) ∈ rest r q S a → ¬turn (r u) x (r v) := by
    rintro _ _ ⟨⟨i,hi,_,_,_,e⟩,_⟩ ht
    rw [← (Prod.mk.inj e).1] at ht
    have ni : i ≠ u ∧ i ≠ v := by
      constructor <;> rintro rfl <;> unfold turn at ht <;> omega
    exact h i (mem_cut.mpr ⟨hi, by grind, by grind⟩) ht
  rcases (neighbours_iff hr S g.2.2.1).mp adj with h|h
  · exact .inl (aux _ _ (.inl rfl) (.inr rfl) h)
  · exact .inr (aux _ _ (.inr rfl) (.inl rfl) h)

private theorem page_gap {P : Fin (m+1) → Fin (m+1) → Prop} (r : Fin (m+1) → ℕ)
    (h : Next S p a) (v : Valid S q P) (hp : P p a) :
    ∀ x y, (x,y) ∈ rest r q S a → ¬ turn (q p) y (q a) := by
  rintro _ _ ⟨⟨_,_,j,hj,_,e⟩,_⟩
  rw [← (Prod.mk.inj e).2]
  exact v p h.1 a h.2.1 hp j hj

open PetalTriangle

/-- Induct on destabilizations. Keeping the current size in the predicate
separates the formal one-entry convention from genuine closed polygons. -/
theorem polygon_induction {P : Fin (m+1) → Fin (m+1) → Prop}
    (hr : Function.Injective r) (hq : Function.Injective q)
    (v : Valid S q P) (u : Simple r S P) (A : ℕ → Set (ℕ × ℕ) → Prop)
    (one : ∀ a p, A 1 {(a,p)})
    (two : ∀ a b p q, a ≠ b → p ≠ q → A 2 {(a,p),(a,q),(b,q),(b,p)})
    (step : ∀ {k a b p q : ℕ} {E : Set (ℕ × ℕ)}, 3 ≤ k →
      a ≠ b → p ≠ q → (∀ x y, (x,y) ∈ E → x ≠ a ∧ y ≠ q) → (b,p) ∉ E →
      ((∀ x y, (x,y) ∈ E → ¬turn a x b) ∨ (∀ x y, (x,y) ∈ E → ¬turn b x a) ∨
        (∀ x y, (x,y) ∈ E → ¬turn p y q)) →
      A (k-1) (insert (b,p) E) →
      A k (insert (a,p) (insert (a,q) (insert (b,q) E)))) : A S.card (polygon r q S) := by
  induction u with
  | @base T P h =>
    rcases h with h|h
    · obtain ⟨x,rfl⟩ := card_eq_one.mp h
      rw [single_edge, card_singleton]
      exact one _ _
    · obtain ⟨x,y,hne,rfl⟩ := card_eq_two.mp h
      rw [square_edges r q hne,card_pair hne]
      exact two _ _ _ _ (hr.ne hne) (hq.ne hne.symm)
  | @vertex T P a b sz g adj _ ih =>
    obtain ⟨p,h⟩ := pred_exists g
    rw [split_old h g hr hq]
    apply step (E := rest r q T a) sz (hr.ne g.2.2.1) (hq.ne h.2.2.1)
      (fun _ _ he => he.2) (fresh h g hr hq sz)
    · exact (binding_gap hr g q adj).imp_right Or.inl
    · rw [← split_new h g hr hq sz]
      simpa only [card_erase_of_mem g.1] using ih (valid_erase hq v g.1)
  | @page T P a p sz h adj _ ih =>
    obtain ⟨b,g⟩ := succ_exists h
    rw [split_old h g hr hq]
    apply step (E := rest r q T a) sz (hr.ne g.2.2.1) (hq.ne h.2.2.1)
      (fun _ _ he => he.2) (fresh h g hr hq sz)
    · exact .inr (.inr (page_gap r h v adj))
    · rw [← split_new h g hr hq sz]
      simpa only [card_erase_of_mem g.1] using ih (valid_erase hq v g.1)

/-- The discrete destabilization sequence induces elementary triangle
contractions of the associated alternating polygon. -/
theorem reduce {P : Fin (m+1) → Fin (m+1) → Prop}
    (hr : Function.Injective r) (hq : Function.Injective q)
    (v : Valid S q P) (u : Simple r S P) : Reduces (polygon r q S) := by
  exact polygon_induction hr hq v u (fun _ => Reduces) single square
    (fun _ hab hpq clean fresh gap => collapse hab hpq clean fresh gap)

/-- The petal polygon has one join edge for each of the two incidences
of every page with the binding. -/
def petal (w : Equiv.Perm (Fin (2*n+1))) : Set (ℕ × ℕ) :=
  polygon (ranks w true) page univ

theorem petal_reduces {w : Equiv.Perm (Fin (2*n+1))} (hw : Certified w) :
    Reduces (petal w) :=
  reduce (ranks_injective w true) (page_injective n) (page_valid n) hw

/-- Uniform probability of a reduction to the elementary polygon. -/
theorem probability_reduces (n : ℕ) :
    (F (2*n+1) : ℝ) / (2*n+1).factorial ≤
      probability (2*n+1) (fun w => Reduces (petal w)) :=
  probability_lower _ _ (fun _ h => petal_reduces h)

/-- Successive tips in the projection of the traversal are n+1 vertices
apart on the regular (2n+1)-gon. -/
theorem star_step (i : Fin (2*n+1)) :
    page (i+1) = (page i + (n+1)) % (2*n+1) := by
  have hv : (i+1).val = if i.val+1 < 2*n+1 then i.val+1 else 0 := by
    by_cases h : n = 0
    · subst n
      simp
    · rw [Fin.val_add_eq_ite, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      split_ifs <;> omega
  have u := page_le i
  by_cases h : page i + (n+1) < 2*n+1
  · rw [Nat.mod_eq_of_lt h]
    unfold page at *
    split_ifs at * <;> omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    unfold page at *
    split_ifs at * <;> omega

end PetalGrid
