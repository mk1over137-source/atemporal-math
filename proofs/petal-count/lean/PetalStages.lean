/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed the Lean proof.
-/
import PetalUpper
import PetalTimed
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Find
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Alternating stages for matched linear permutations

Number the pairs by longest alternating containment chain, breaking ties
by left endpoints in the nesting order. At each stage count the assignment
of slots in the free order and the opening positions of the nested pairs in
the other. A closing delimiter after each container lets us reconstruct the
old and new comparisons by a single rank argument. The resulting injection
bounds the cardinality of linearly reducible permutations without counting
deletion orders or assuming uniqueness of the matching.
-/

namespace PetalUpper

open Finset

variable {n : ℕ}

/-- Order on which stage s consists of disjoint, adjacent pairs at insertion. -/
def axis (s : ℕ) : Bool := decide (s % 2 = 0)

theorem axis_succ (s : ℕ) : axis (s+1) = !axis s := by
  have he : (s+1)%2 = 0 ↔ ¬ (s%2=0) := by omega
  simp only [axis,he,decide_not]

/-- A chain uses strict containment, alternating between the two orders. -/
def chain {α : Type} (inside : Bool → α → α → Prop) : ℕ → α → Prop
  | 0, _ => True
  | i+1, y => ∃ x, chain inside i x ∧ inside (axis i) x y

private theorem chain_bound {inside : Bool → Fin n → Fin n → Prop}
    (dec : ∀ b x y, inside b x y → y < x) {i x}
    (h : chain inside i x) : i + x.val < n := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    obtain ⟨y, hy, hh⟩ := h
    have h' := ih hy
    have h'' := dec _ _ _ hh
    omega

/-- Assign levels in two transitive nesting orders with a common decreasing
rank. Each positive level lies in a container exactly one level earlier. -/
theorem levels (inside : Bool → Fin n → Fin n → Prop)
    (trans : ∀ b x y z, inside b x y → inside b y z → inside b x z)
    (dec : ∀ b x y, inside b x y → y < x) :
    ∃ s : Fin n → ℕ,
      (∀ b x y, inside b x y → s x ≤ s y ∧ (b = axis (s x) → s x < s y)) ∧
      (∀ y i, s y = i+1 → ∃ x, s x = i ∧ inside (axis i) x y) := by
  classical
  let s := fun x => Nat.findGreatest (fun i => chain inside i x) n
  have top (x) : chain inside (s x) x :=
    Nat.findGreatest_spec (P := fun i => chain inside i x) (Nat.zero_le n) trivial
  have le (i x) (h : chain inside i x) : i ≤ s x :=
    Nat.le_findGreatest (P := fun i => chain inside i x) (by have := chain_bound dec h; omega) h
  have step (b x y) (h : inside b x y) :
      s x ≤ s y ∧ (b = axis (s x) → s x < s y) := by
    by_cases e : b = axis (s x)
    · subst b
      have l := le (s x + 1) y ⟨x,top x,h⟩
      exact ⟨by omega, fun _ => l⟩
    refine ⟨?_, fun e' => (e e').elim⟩
    have hx := top x
    cases he : s x with
    | zero => omega
    | succ i =>
      rw [he, axis_succ] at e
      rw [he] at hx
      have hb : b = axis i := by
        cases b <;> cases hh : axis i <;> simp [hh] at e ⊢
      subst b
      obtain ⟨z, hz, hxz⟩ := hx
      exact le _ _ ⟨z,hz,trans _ _ _ _ hxz h⟩
  refine ⟨s,step,?_⟩
  intro y i h
  induction y using WellFounded.induction (measure fun x : Fin n => n - x.val).wf with
  | h y ih =>
    have hy := top y
    rw [h] at hy
    obtain ⟨x, hx, hxy⟩ := hy
    have hx₁ := le i _ hx
    have hx₂ := (step _ _ _ hxy).1
    rcases eq_or_lt_of_le hx₁ with e | t
    · exact ⟨x,e.symm,hxy⟩
    have dt := dec _ _ _ hxy
    obtain ⟨z,hz,hzx⟩ := ih x (show n - x.val < n - y.val by omega) (by omega)
    exact ⟨z,hz,trans _ _ _ _ hzx hxy⟩

/-- Endpoints in each order. The bit records whether the two left endpoints
correspond under the permutation. Labels are sorted by level, then by
left endpoint in the order in which nesting is allowed. -/
structure Diagram (n : ℕ) where
  /-- Opening endpoint, indexed by axis and pair. -/
  l : Bool → ℕ → ℕ
  /-- Closing endpoint, indexed by axis and pair. -/
  r : Bool → ℕ → ℕ
  /-- True if the left position is sent to the right height. -/
  flip : ℕ → Bool
  /-- Alternating level of each pair. -/
  s : ℕ → ℕ
  proper : ∀ b x, x < n → l b x < r b x
  disj : ∀ b x y, x < n → y < n → l b x < l b y →
    r b x < l b y ∨ (r b y < r b x ∧ s x ≤ s y ∧ (b = axis (s x) → s x < s y))
  distinct : ∀ b x y, x < n → y < n → x ≠ y → l b x ≠ l b y
  sorted : ∀ x y, x < y → y < n →
    s x < s y ∨ (s x = s y ∧ l (!axis (s x)) x < l (!axis (s x)) y)
  parent : ∀ y i, y < n → s y = i+1 →
    ∃ x, x < n ∧ s x = i ∧ l (axis i) x < l (axis i) y ∧ r (axis i) y < r (axis i) x

/-- Timestamps determine a pair of noninterleaving interval orders. -/
private theorem ordered_intervals (e : Fin n × Bool ≃ Fin (2*n)) (he : Ordered e)
    (p : Fin n → Bool)
    {x y : Fin n} (hlt : e (x,p x) < e (y,p y)) :
    e (x,!p x) < e (y,p y) ∨ (e (y,!p y) < e (x,!p x) ∧ y < x) := by
  rcases lt_or_ge (e (x,!p x)) (e (y,p y)) with h|h
  · exact .inl h
  have hne : x ≠ y := by intro hh; subst y; exact lt_irrefl _ hlt
  have aux (b : Bool) : e (y,b) ≠ e (x,!p x) :=
    fun h' => hne (congrArg Prod.fst (e.injective h'.symm))
  have lt := lt_of_le_of_ne h (aux _)
  have d := he _ _ hlt lt
  refine .inr ⟨?_,d⟩
  by_contra! f
  have d' := he _ _ lt (lt_of_le_of_ne f (Ne.symm (aux _)))
  exact (lt_asymm d d')

private theorem choose_first (e : Fin n × Bool ≃ Fin (2*n)) :
    ∃ p : Fin n → Bool, ∀ x, e (x,p x) < e (x,!p x) := by
  refine ⟨fun x => decide (e (x,true) < e (x,false)), fun x => ?_⟩
  have h : e (x,true) ≠ e (x,false) := e.injective.ne (by simp)
  rcases lt_or_gt_of_ne h with h|h
  · simp [h]
  · simpa [not_lt.mpr h.le] using h


/-- Select the left or right endpoint with a bit. -/
def edge (D : Diagram n) (b : Bool) (x : ℕ) (t : Bool) : ℕ := if t then D.r b x else D.l b x

/-- Every rank occurs and the two endpoint orders correspond under w. -/
def Represents (D : Diagram n) (w : Equiv.Perm (Fin (2*n))) : Prop :=
  (∀ b (z : Fin (2*n)), ∃ x < n, ∃ t, edge D b x t = z.val) ∧
  ∀ x < n, ∀ t, ∃ z : Fin (2*n), edge D false x t = z.val ∧
    edge D true x (t ^^ D.flip x) = (w z).val

private theorem sort_stages (s : Fin n → ℕ) (l : Bool → Fin n → ℕ)
    (inj : ∀ b, Function.Injective (l b)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ x y, x < y →
      s (σ x) < s (σ y) ∨ (s (σ x) = s (σ y) ∧
        l (!axis (s (σ x))) (σ x) < l (!axis (s (σ x))) (σ y)) := by
  let f := fun x => toLex (s x,l (!axis (s x)) x)
  refine ⟨Tuple.sort f,fun x y h => ?_⟩
  have le := Prod.Lex.le_iff.mp (Tuple.monotone_sort f h.le)
  rcases le with hs|⟨hs,hl⟩
  · exact .inl hs
  simp only [f, Function.comp_apply, ofLex_toLex] at hs hl
  rw [← hs] at hl
  exact .inr ⟨hs,lt_of_le_of_ne hl ((inj _).ne ((Tuple.sort f).injective.ne h.ne))⟩

private def padded {α : Type} [Inhabited α] (f : Fin n → α) (x : ℕ) : α :=
  if h : x < n then f ⟨x,h⟩ else default

private theorem ranked (e : Bool → Fin n × Bool ≃ Fin (2*n))
    (he : ∀ b, Ordered (e b)) (p : Bool → Fin n → Bool)
    (hp : ∀ b x, e b (x,p b x) < e b (x,!p b x)) :
    ∃ (s : Fin n → ℕ),
      (∀ b x y, e b (x,p b x) < e b (y,p b y) →
        e b (x,!p b x) < e b (y,p b y) ∨ (e b (y,!p b y) < e b (x,!p b x) ∧
          s x ≤ s y ∧ (b = axis (s x) → s x < s y))) ∧
      (∀ y i, s y = i+1 → ∃ x, s x = i ∧ e (axis i) (x,p (axis i) x) <
        e (axis i) (y,p (axis i) y) ∧ e (axis i) (y,!p (axis i) y) <
        e (axis i) (x,!p (axis i) x)) := by
  let nest := fun b x y => e b (x,p b x) < e b (y,p b y) ∧ e b (y,!p b y) < e b (x,!p b x)
  have dec (b x y) (h : nest b x y) : y < x := by
    rcases ordered_intervals _ (he b) (p b) h.1 with f|g
    · exact False.elim ((lt_trans (lt_trans (hp b y) h.2) f).false)
    · exact g.2
  obtain ⟨s,hs,hpar⟩ := levels nest
    (fun _ _ _ _ h t => ⟨lt_trans h.1 t.1, lt_trans t.2 h.2⟩) dec
  refine ⟨s,?_,hpar⟩
  intro b x y h
  rcases ordered_intervals _ (he b) (p b) h with f|g
  · exact .inl f
  exact .inr ⟨g.1,hs _ _ _ ⟨h,g.1⟩⟩

private theorem make_diagram (e : Bool → Fin n × Bool ≃ Fin (2*n))
    (he : ∀ b, Ordered (e b)) (p : Bool → Fin n → Bool)
    (hp : ∀ b x, e b (x,p b x) < e b (x,!p b x)) :
    ∃ (D : Diagram n) (σ : Equiv.Perm (Fin n)),
      (∀ b (x : Fin n) (t : Bool), edge D b x.val t =
        (e b (σ x,t ^^ p b (σ x))).val) ∧
      (∀ x : Fin n, D.flip x.val = (p false (σ x) ^^ p true (σ x))) := by
  obtain ⟨s,hs,hpar⟩ := ranked e he p hp
  let l := fun b x => (e b (x,p b x)).val
  let r := fun b x => (e b (x,!p b x)).val
  have inj (b) : Function.Injective (l b) :=
    fun _ _ h => congrArg Prod.fst ((e b).injective (Fin.ext h))
  obtain ⟨σ,hσ⟩ := sort_stages s l inj
  let D : Diagram n :=
    { l := fun b => padded (l b ∘ σ)
      r := fun b => padded (r b ∘ σ)
      flip := padded (fun x => p false (σ x) ^^ p true (σ x))
      s := padded (s ∘ σ)
      proper := by
        intro b x hx
        simp only [padded,dite_eq_left hx,Function.comp_apply]
        exact hp b (σ ⟨x,hx⟩)
      disj := by
        intro b x y hx hy
        simp only [padded,dite_eq_left hx,dite_eq_left hy,Function.comp_apply]
        exact hs b (σ ⟨x,hx⟩) (σ ⟨y,hy⟩)
      distinct := by
        intro b x y hx hy h
        simp only [padded,dite_eq_left hx,dite_eq_left hy,Function.comp_apply]
        exact (inj b).ne (σ.injective.ne (fun w => h (congrArg Fin.val w)))
      sorted := by
        intro x y h hy
        simp only [padded,dite_eq_left (lt_trans h hy),dite_eq_left hy,Function.comp_apply]
        exact hσ ⟨x,lt_trans h hy⟩ ⟨y,hy⟩ h
      parent := by
        intro y i hy
        simp only [padded,dite_eq_left hy,Function.comp_apply]
        intro h
        obtain ⟨x,hx,ha,hb⟩ := hpar _ _ h
        refine ⟨(σ.symm x).val,(σ.symm x).isLt,?_⟩
        simp only [dite_eq_left (σ.symm x).isLt,Fin.eta,Equiv.apply_symm_apply]
        exact ⟨hx,ha,hb⟩ }
  refine ⟨D,σ,?_,by simp [D,padded]⟩
  intro b x t
  cases t <;> simp [edge,D,padded,l,r]

theorem timed_represents {w : Equiv.Perm (Fin (2*n))} (h : Timed w) :
    ∃ D : Diagram n, Represents D w := by
  obtain ⟨f,hf,hg⟩ := h
  let e : Bool → Fin n × Bool ≃ Fin (2*n) := fun b => if b then f.trans w else f
  have he : ∀ b, Ordered (e b) := by rintro (_|_) <;> assumption
  choose p hp using fun b => choose_first (e b)
  obtain ⟨D,σ,hedge,hflip⟩ := make_diagram e he p hp
  refine ⟨D,?_,?_⟩
  · intro b z
    obtain ⟨⟨x,t⟩,rfl⟩ := (e b).surjective z
    refine ⟨(σ.symm x).val,(σ.symm x).isLt,t ^^ p b x,?_⟩
    rw [hedge]
    simp
  intro x hx t
  let i : Fin n := ⟨x,hx⟩
  refine ⟨f (σ i,t ^^ p false (σ i)),hedge false i t,?_⟩
  rw [hedge true i,hflip i,← Bool.xor_assoc]
  simp [e]

variable {D E : Diagram n} {m p k i : ℕ}

/-- The part of the endpoint orders determined by the first m pairs. -/
structure Agrees (D E : Diagram n) (m : ℕ) : Prop where
  flip : ∀ x < m, D.flip x = E.flip x
  ll : ∀ b x y, x < m → y < m → (D.l b x < D.l b y ↔ E.l b x < E.l b y)
  rl : ∀ b x y, x < m → y < m → (D.r b x < D.l b y ↔ E.r b x < E.l b y)

private theorem compares (D : Diagram n) (b : Bool) {x y : ℕ} (hx : x < n) (hy : y < n) :
    (D.l b x < D.r b y ↔ ¬ D.r b y < D.l b x) ∧
    (D.r b x < D.r b y ↔ D.r b x < D.l b y ∨ (D.l b y < D.l b x ∧ ¬ D.r b y < D.l b x)) := by
  have px := D.proper b x hx
  have py := D.proper b y hy
  by_cases e : x = y
  · subst x; omega
  rcases lt_or_gt_of_ne (D.distinct b x y hx hy e) with a|a
  · have := D.disj b x y hx hy a
    omega
  have := D.disj b y x hy hx a
  omega

private theorem agrees_edges (h : Agrees D E m) (hm : m ≤ n) (b : Bool) {x y : ℕ}
    (hx : x < m) (hy : y < m) (t u : Bool) :
    edge D b x t < edge D b y u ↔ edge E b x t < edge E b y u := by
  have hd := compares D b (hx.trans_le hm) (hy.trans_le hm)
  have he := compares E b (hx.trans_le hm) (hy.trans_le hm)
  cases t <;> cases u <;> simp [edge,hd.1,he.1,hd.2,he.2,h.ll b x y hx hy,
    h.ll b y x hy hx,h.rl b y x hy hx,h.rl b x y hx hy]

private theorem edge_mono (h : Agrees D E n) (b : Bool)
    (full : ∀ z : Fin (2*n), ∃ x < n, ∃ t, edge D b x t = z.val)
    {j : ℕ} (hj : j ≤ 2*n) {x : ℕ} (hx : x < n) (t : Bool) (hu : j ≤ edge D b x t) :
    j ≤ edge E b x t := by
  induction j generalizing x t with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    obtain ⟨y,hy,u,he⟩ := full ⟨j,hj⟩
    change edge D b y u = j at he
    have lt := (agrees_edges h le_rfl b hy hx u t).mp (by omega)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega) hy u he.ge) lt)

theorem agrees_symm (a : Agrees D E m) : Agrees E D m :=
  ⟨fun x hx => (a.flip x hx).symm,fun b x y hx hy => (a.ll b x y hx hy).symm,
    fun b x y hx hy => (a.rl b x y hx hy).symm⟩

private theorem edge_eq {w v : Equiv.Perm (Fin (2*n))} (h : Agrees D E n)
    (d : Represents D w) (e : Represents E v) (b : Bool) (x) (hx : x < n) (t) :
    edge D b x t = edge E b x t := by
  have h' := agrees_symm h
  have lt {A : Diagram n} {u : Equiv.Perm (Fin (2*n))} (k : Represents A u) :
      edge A b x t < 2*n := by
    cases b
    · obtain ⟨z,hz,_⟩ := k.2 x hx t
      exact hz ▸ z.isLt
    obtain ⟨z,_,hz⟩ := k.2 x hx (t ^^ A.flip x)
    simp at hz
    exact hz ▸ (u z).isLt
  exact le_antisymm (edge_mono h b (d.1 b) (lt d).le hx t le_rfl)
    (edge_mono h' b (e.1 b) (lt e).le hx t le_rfl)

theorem determined {w v : Equiv.Perm (Fin (2*n))} (h : Agrees D E n)
    (d : Represents D w) (e : Represents E v) : w = v := by
  apply Equiv.ext
  intro z
  obtain ⟨x,hx,t,hz⟩ := d.1 false z
  obtain ⟨u,hu,h₁⟩ := d.2 x hx t
  obtain ⟨a,ha,h₂⟩ := e.2 x hx t
  have ueq : u = z := Fin.ext (hu.symm.trans hz)
  have aeq : a = z := Fin.ext (ha.symm.trans ((edge_eq h d e false x hx t).symm.trans hz))
  subst u a
  rw [edge_eq h d e true x hx, h.flip x hx] at h₁
  exact Fin.ext (h₁.symm.trans h₂)

/-- Number of pairs at levels strictly below i. -/
def prefixSize (D : Diagram n) (i : ℕ) := #{x ∈ range n | D.s x < i}

/-- The previous level supplies containers. Use a single initial container. -/
def prevSize (D : Diagram n) : ℕ → ℕ
  | 0 => 1
  | i+1 => prefixSize D (i+1) - prefixSize D i

theorem prefix_le (D : Diagram n) (i) : prefixSize D i ≤ n :=
  (card_filter_le _ _).trans_eq (card_range _)

theorem prefix_iff (D : Diagram n) {x : ℕ} (hx : x < n) (i) :
    x < prefixSize D i ↔ D.s x < i := by
  have he : {y ∈ range n | D.s y < i} = range (prefixSize D i) := by
    have sub : {y ∈ range n | D.s y < i} ⊆ range (prefixSize D i) := by
      intro y hy
      simp only [mem_filter,mem_range] at hy ⊢
      have le : range (y+1) ⊆ {z ∈ range n | D.s z < i} := by
        intro z hz
        have hzy := mem_range.mp hz
        simp only [mem_filter,mem_range]
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hzy) with lt|rfl
        · have := D.sorted z y lt hy.1
          omega
        exact hy
      have h := card_le_card le
      rwa [card_range] at h
    exact eq_of_subset_of_card_le sub (card_range _).le
  simpa [hx] using (show x ∈ range (prefixSize D i) ↔ x ∈ {y ∈ range n | D.s y < i}
    from by rw [he])

private theorem level_at (D : Diagram n) (m i) (hm : prefixSize D i = m) (hn : m < n) :
    D.s m = i := by
  have low : i ≤ D.s m := by have := prefix_iff D hn i; omega
  by_contra! ne
  have s : D.s m = (D.s m - 1)+1 := by omega
  obtain ⟨x,hx,h,_⟩ := D.parent m (D.s m - 1) hn s
  have xm : x < m := by
    by_contra! tx
    rcases eq_or_lt_of_le tx with rfl|lt
    · omega
    have := D.sorted m x lt hx
    omega
  have := (prefix_iff D hx i).mp (by omega)
  omega

/-- Here m pairs precede level i, p is the previous level's size
(one for the first), k is the new size. -/
structure Block (D : Diagram n) (m p k i : ℕ) : Prop where
  old : prefixSize D i = m
  prev : prevSize D i = p
  total : prefixSize D (i+1) = m+k

private theorem width (D : Diagram n) (hm : prefixSize D i = m) (hn : m < n) :
    ∃ k, 0 < k ∧ Block D m (prevSize D i) k i := by
  have lt := (prefix_iff D hn (i+1)).mpr (Nat.lt_succ_iff.mpr (level_at D m i hm hn).le)
  exact ⟨prefixSize D (i+1)-m, by omega, hm,rfl,by omega⟩

variable {x y : ℕ}

theorem block_le (h : Block D m p k i) : m+k ≤ n :=
  h.total ▸ prefix_le D _

theorem block_level (h : Block D m p k i) (hx : x < k) : D.s (m+x) = i := by
  have hn := block_le h
  have hx' : m+x < n := by omega
  have a := prefix_iff D hx' i
  have b := prefix_iff D hx' (i+1)
  rw [h.old] at a
  rw [h.total] at b
  omega

private theorem old_level (h : Block D m p k i) (hx : x < m) : D.s x < i := by
  have := block_le h
  exact (prefix_iff D (show x < n by omega) i).mp (by rw [h.old]; exact hx)

private theorem on_free (h : Block D m p k i) (hx : x < k) (hy : y < m+k) :
    D.r (axis i) (m+x) < D.l (axis i) y ↔ D.l (axis i) (m+x) < D.l (axis i) y := by
  have hn := block_le h
  have nx : m+x < n := by omega
  have ny : y < n := by omega
  have le : D.s y < i+1 := (prefix_iff D ny _).mp (by rw [h.total]; exact hy)
  refine ⟨lt_trans (D.proper _ _ nx),fun a => ?_⟩
  rcases D.disj _ _ _ nx ny a with b|b
  · exact b
  have := b.2.2 (congrArg axis (block_level h hx).symm)
  rw [block_level h hx] at this
  omega

private theorem on_tree (h : Block D m p k i) (hx : x < k) (hy : y < k) :
    D.l (!axis i) (m+x) < D.l (!axis i) (m+y) ↔ x < y := by
  have hn := block_le h
  rcases lt_trichotomy x y with lt|eq|gt
  · have t := D.sorted (m+x) (m+y) (by omega) (by omega)
    rw [block_level h hx,block_level h hy] at t
    exact iff_of_true (t.resolve_left (lt_irrefl _)).2 lt
  · simp [eq]
  have t := D.sorted (m+y) (m+x) (by omega) (by omega)
  rw [block_level h hx,block_level h hy] at t
  exact iff_of_false (not_lt_of_gt (t.resolve_left (lt_irrefl _)).2) (not_lt_of_gt gt)

/-- Relative order plus the number of old points before a new point
determines all mixed comparisons. -/
private theorem filter_unique {α : Type} (s : Finset α) {f g : α → ℕ}
    (h : ∀ a ∈ s, ∀ b ∈ s, (f a < f b ↔ g a < g b))
    {u v : ℕ} (e : #{a ∈ s | f a < u} = #{a ∈ s | g a < v}) :
    {a ∈ s | f a < u} = {a ∈ s | g a < v} := by
  apply eq_of_subset_of_card_le _ e.ge
  intro x hx
  obtain ⟨xs,fx⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨xs,?_⟩
  by_contra! gx
  have sub : {a ∈ s | g a < v} ⊆ {a ∈ s | f a < u} := by
    intro y hy
    obtain ⟨ys,gy⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨ys,lt_trans ((h y ys x xs).mpr (by omega)) fx⟩
  have lt := card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨x,hx,by simp [gx.not_gt]⟩)
  omega

private theorem filter_inc {α : Type} (s : Finset α) (f : α → ℕ)
    {u v : ℕ} (le : u ≤ v) : #{a ∈ s | f a < u} ≤ #{a ∈ s | f a < v} :=
  card_le_card (fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans_le le⟩)

private def oldEnds (m : ℕ) : Finset (ℕ × Bool) := range m ×ˢ univ

private def indexEnd (D : Diagram n) (b : Bool) (a : ℕ × Bool) := edge D b a.1 a.2

/-- The slot of each new pair, counting each old endpoint and each new pair once. -/
def slot (D : Diagram n) (m k i x : ℕ) :=
  #{a ∈ oldEnds m | indexEnd D (axis i) a < D.l (axis i) (m+x)} +
  #{a ∈ range k | D.l (axis i) (m+a) < D.l (axis i) (m+x)}

theorem slot_lt (D : Diagram n) (m i : ℕ) (hx : x < k) : slot D m k i x < 2*m+k := by
  have h : #(oldEnds m) = 2*m := by simp [oldEnds,mul_comm]
  have lt : #{a ∈ range k | D.l (axis i) (m+a) < D.l (axis i) (m+x)} < k := by
    apply lt_of_lt_of_eq _ (card_range k)
    exact card_lt_card ((ssubset_iff_of_subset (filter_subset _ _)).mpr
      ⟨x,mem_range.mpr hx,by simp⟩)
  exact Nat.add_lt_add_of_le_of_lt ((card_filter_le _ _).trans_eq h) lt

private theorem slot_mono (hx : x < k)
    (lt : D.l (axis i) (m+x) < D.l (axis i) (m+y)) :
    slot D m k i x < slot D m k i y := by
  refine Nat.add_lt_add_of_le_of_lt (filter_inc _ (indexEnd D (axis i)) lt.le) ?_
  have sub : {a ∈ range k | D.l (axis i) (m+a) < D.l (axis i) (m+x)} ⊆
      {a ∈ range k | D.l (axis i) (m+a) < D.l (axis i) (m+y)} :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,lt_trans (mem_filter.mp h).2 lt⟩
  exact card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨x,by simp [hx,lt],by simp⟩)

theorem slot_iff (D : Diagram n) (m i : ℕ) (hx : x < k) (hy : y < k) :
    slot D m k i x < slot D m k i y ↔ D.l (axis i) (m+x) < D.l (axis i) (m+y) := by
  refine ⟨fun lt => ?_,slot_mono hx⟩
  by_contra! le
  rcases eq_or_lt_of_le le with e|l
  · simp [slot,e] at lt
  exact (slot_mono hy l).not_ge lt.le

private theorem filter_iff {α : Type} {s : Finset α} {f g : α → Prop}
    [DecidablePred f] [DecidablePred g] (h : s.filter f = s.filter g) {a : α} (ha : a ∈ s) :
    f a ↔ g a := by
  have h' : a ∈ s.filter f ↔ a ∈ s.filter g := by rw [h]
  simpa only [mem_filter,ha,true_and] using h'

private theorem slots_determine (hm : m ≤ n)
    (old : Agrees D E m) (hs : ∀ z < k, slot D m k i z = slot E m k i z)
    (hx : x < k) (hy : y < m) (t : Bool) :
    edge D (axis i) y t < D.l (axis i) (m+x) ↔ edge E (axis i) y t < E.l (axis i) (m+x) := by
  have eq : {a ∈ range k | D.l (axis i) (m+a) < D.l (axis i) (m+x)} =
      {a ∈ range k | E.l (axis i) (m+a) < E.l (axis i) (m+x)} := by
    refine filter_congr fun a ha => ?_
    have ha' := mem_range.mp ha
    rw [← slot_iff D m i ha' hx,← slot_iff E m i ha' hx,hs a ha',hs x hx]
  have hc := hs x hx
  unfold slot at hc
  rw [eq] at hc
  have sub := filter_unique (oldEnds m) (f := indexEnd D (axis i)) (g := indexEnd E (axis i))
    (fun a ha b hb => agrees_edges old hm _ (mem_range.mp (mem_product.mp ha).1)
      (mem_range.mp (mem_product.mp hb).1) _ _) (Nat.add_right_cancel hc)
  have mem : (y,t) ∈ oldEnds m := by simp [oldEnds,hy]
  exact filter_iff sub mem

/-- Count the completed containers of the preceding level. -/
def below (D : Diagram n) (m p i x : ℕ) :=
  {z ∈ Ico (m-p) m | D.r (!axis i) z < D.l (!axis i) (m+x)}

private theorem container (h : Block D m p k (i+1)) (hx : x < k) :
    ∃ a ∈ Ico (m-p) m, D.s a = i ∧ D.l (axis i) a < D.l (axis i) (m+x) ∧
      D.r (axis i) (m+x) < D.r (axis i) a := by
  have hn := block_le h
  obtain ⟨a,ha,hl,h1,h2⟩ := D.parent (m+x) _ (by omega) (block_level h hx)
  have hlo := prefix_iff D ha i
  have hhi := prefix_iff D ha (i+1)
  have := h.prev
  rw [prevSize,h.old] at this
  rw [h.old] at hhi
  exact ⟨a,mem_Ico.mpr (by omega),hl,h1,h2⟩

theorem below_lt (h : Block D m p k i) (hx : x < k) : #(below D m p i x) < p := by
  cases i with
  | zero =>
    have hm := h.old
    have hp := h.prev
    simp [prevSize] at hp
    simp [prefixSize] at hm
    simp [below,← hm,← hp]
  | succ i =>
    obtain ⟨a,ha,_,_,hr⟩ := container h hx
    have hn := block_le h
    have lt := (D.proper (axis i) (m+x) (by omega)).trans hr
    have sub : below D m p (i+1) x ⊆ Ico (m-p) m := filter_subset _ _
    have hc := card_lt_card ((ssubset_iff_of_subset sub).mpr
      ⟨a,ha,by simp [below,axis_succ,lt.not_gt]⟩)
    rw [Nat.card_Ico] at hc
    omega

private theorem old_before_parent (D : Diagram n) {a z : ℕ} (ha : a < n) (hz : z < n)
    (hs : D.s z ≤ D.s a) (t : Bool) :
    edge D (axis (D.s a)) z t < D.r (axis (D.s a)) a →
      edge D (axis (D.s a)) z t ≤ D.l (axis (D.s a)) a := by
  let b := axis (D.s a)
  by_cases h : a = z
  · subst z; cases t <;> simp [edge]
  have px := D.proper b z hz
  have py := D.proper b a ha
  rcases lt_or_gt_of_ne (D.distinct b a z ha hz h) with lt|gt
  · have q := D.disj b a z ha hz lt
    have le : D.r b a < D.l b z := q.resolve_right (fun hh => (hh.2.2 rfl).not_ge hs)
    cases t <;> simp only [edge, Bool.false_eq_true, ite_false, ite_true] <;>
      unfold b at * <;> omega
  have q := D.disj b z a hz ha gt
  cases t <;> simp only [edge, Bool.false_eq_true, ite_false, ite_true] <;>
    unfold b at * <;> omega

/-- A position in a word of p Dyck paths with one extra closing delimiter
after each path. Count the x earlier openings, all earlier closings, and
the completed containers of the previous level. -/
def token (D : Diagram n) (m p i x : ℕ) :=
  x + #{a ∈ Ico (m-p) (m+x) | D.r (!axis i) a < D.l (!axis i) (m+x)}

theorem token_lt (h : Block D m p k i) (hx : x < k) : token D m p i x < p+2*x := by
  have sub : {a ∈ Ico (m-p) (m+x) | D.r (!axis i) a < D.l (!axis i) (m+x)} ⊆
      below D m p i x ∪ Ico m (m+x) := by
    intro a ha
    simp only [mem_filter, mem_Ico, below, mem_union] at ha ⊢
    omega
  have hc := (card_le_card sub).trans (card_union_le _ _)
  rw [Nat.card_Ico] at hc
  have := below_lt h hx
  unfold token
  omega

theorem token_mono (h : Block D m p k i) (lt : x < y) (hy : y < k) :
    token D m p i x < token D m p i y := by
  refine Nat.add_lt_add_of_lt_of_le lt (card_le_card ?_)
  intro z hz
  obtain ⟨hz,lt'⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Ico.mp hz).1,(mem_Ico.mp hz).2.trans
    (Nat.add_lt_add_left lt m)⟩,lt'.trans ((on_tree h (lt.trans hy) hy).mpr lt)⟩

private theorem token_right (hm : m+x ≤ n) (old : Agrees D E (m+x))
    (eq : token D m p i x = token E m p i x)
    (hy : y ∈ Ico (m-p) (m+x)) :
    D.r (!axis i) y < D.l (!axis i) (m+x) ↔ E.r (!axis i) y < E.l (!axis i) (m+x) := by
  exact filter_iff (filter_unique _ (f := D.r (!axis i)) (g := E.r (!axis i))
    (fun a ha b hb => agrees_edges old hm _ (mem_Ico.mp ha).2 (mem_Ico.mp hb).2
      true true) (Nat.add_left_cancel eq)) hy

private theorem token_mixed (h : Block D m p k i) (e : Block E m p k i)
    (old : Agrees D E (m+x)) (hx : x < k) (eq : token D m p i x = token E m p i x)
    (hy : y < m) (t : Bool) (a : edge D (!axis i) y t < D.l (!axis i) (m+x)) :
    edge E (!axis i) y t < E.l (!axis i) (m+x) := by
  cases i with
  | zero => have := old_level h hy; omega
  | succ i =>
    have hn := block_le h
    obtain ⟨z,hz,hs,left,right⟩ := container e hx
    have hz' := (mem_Ico.mp hz).2
    have r := token_right (by omega) old eq (mem_Ico.mpr
      ⟨(mem_Ico.mp hz).1,hz'.trans_le (Nat.le_add_right _ x)⟩)
    simp only [axis_succ,Bool.not_not] at a r ⊢
    have gt := (E.proper (axis i) (m+x) (by omega)).trans right
    have gt' := r.not.mpr gt.not_gt
    have le := old_before_parent E (a := z) (z := y) (by omega) (by omega)
      (by have := old_level e hy; omega) t
    rw [hs] at le
    exact lt_of_le_of_lt (le ((agrees_edges old (by omega) (axis i) (by omega : y < m+x)
      (by omega : z < m+x) t true).mp (lt_of_lt_of_le a (not_lt.mp gt')))) left

/-- The three entries of a stage code, compared component by component. -/
structure SameCode (D E : Diagram n) (m p k i : ℕ) : Prop where
  orientation : ∀ x < k, D.flip (m+x) = E.flip (m+x)
  free : ∀ x < k, slot D m k i x = slot E m k i x
  nested : ∀ x < k, token D m p i x = token E m p i x

private theorem earlier_end (h : Block D m p k i) (e : Block E m p k i)
    (a : Agrees D E (m+x)) (hc : SameCode D E m p k i)
    (hx : x < k) (hy : y < m+x) (b t : Bool) :
    edge D b y t < D.l b (m+x) ↔ edge E b y t < E.l b (m+x) := by
  rcases (show b = axis i ∨ b = !axis i by cases b <;> cases axis i <;> simp) with rfl|rfl
  · by_cases h' : y < m
    · have old : Agrees D E m :=
        ⟨fun z hz => a.flip z (by omega),
          fun b u v hu hv => a.ll b u v (by omega) (by omega),
          fun b u v hu hv => a.rl b u v (by omega) (by omega)⟩
      exact slots_determine ((Nat.le_add_right _ _).trans (block_le h)) old hc.free hx h' t
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h')
    have hz : z < k := by omega
    have iff : D.l (axis i) (m+z) < D.l (axis i) (m+x) ↔
        E.l (axis i) (m+z) < E.l (axis i) (m+x) := by
      rw [← slot_iff D m i hz hx,← slot_iff E m i hz hx,hc.free _ hz,hc.free _ hx]
    cases t
    · exact iff
    exact (on_free h hz (show m+x < m+k by omega)).trans
      (iff.trans (on_free e hz (show m+x < m+k by omega)).symm)
  by_cases h' : y < m
  · exact ⟨token_mixed h e a hx (hc.nested _ hx) h' t,
      token_mixed e h (agrees_symm a) hx (hc.nested _ hx).symm h' t⟩
  cases t
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h')
    have hz : z < k := by omega
    exact (on_tree h hz hx).trans (on_tree e hz hx).symm
  exact token_right (by have := block_le h; omega) a (hc.nested _ hx)
    (mem_Ico.mpr ⟨by omega,hy⟩)

private theorem earlier_reverse (h : Block D m p k i) (hx : x < k) (hy : y < m+x)
    (b : Bool) : (D.l b (m+x) < D.l b y ↔ ¬ D.l b y < D.l b (m+x)) ∧
      (D.r b (m+x) < D.l b y ↔ ¬ D.l b y < D.l b (m+x)) := by
  have hn := block_le h
  have lt : m+x < n := by omega
  have py := D.proper b (m+x) lt
  have ne := D.distinct b (m+x) y lt (by omega) hy.ne'
  have comp : D.l b (m+x) < D.l b y ↔ ¬ D.l b y < D.l b (m+x) := by omega
  refine ⟨comp, Iff.trans ⟨lt_trans py,fun l => ?_⟩ comp⟩
  by_cases t : y < m
  · have := D.disj b _ _ lt (hy.trans lt) l
    have := old_level h t
    have := block_level h hx
    omega
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp t)
  rcases (show b = axis i ∨ b = !axis i by cases b <;> cases axis i <;> simp) with rfl|rfl
  · exact (on_free h hx (by omega)).mpr l
  have := (on_tree h hx (show z < k by omega)).mp l
  omega

theorem extend (h : Block D m p k i) (e : Block E m p k i)
    (old : Agrees D E m) (hc : SameCode D E m p k i) : Agrees D E (m+k) := by
  suffices ∀ x ≤ k, Agrees D E (m+x) from this _ le_rfl
  intro x hx
  induction x with
  | zero => exact old
  | succ x ih =>
    have a := ih (by omega)
    have f {z : ℕ} (hz : z < m+x) := earlier_end h e a hc (show x < k by omega) hz
    have lt : m+x < n := by have := block_le h; omega
    rw [← add_assoc]
    refine ⟨?_,?_,?_⟩
    · intro y hy
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hy) with t|rfl
      · exact a.flip _ t
      exact hc.orientation _ hx
    · intro b y z hy hz
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hy) with t|rfl <;>
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hz) with u|rfl
      · exact a.ll b y z t u
      · exact f t b false
      · rw [(earlier_reverse h hx u b).1,(earlier_reverse e hx u b).1]
        exact (f u b false).not
      simp
    intro b y z hy hz
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hy) with t|rfl <;>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hz) with u|rfl
    · exact a.rl b y z t u
    · exact f t b true
    · rw [(earlier_reverse h hx u b).2,(earlier_reverse e hx u b).2]
      exact (f u b false).not
    exact iff_of_false (D.proper b _ lt).not_gt (E.proper b _ lt).not_gt

/-- Possible opening positions among k pairs in p consecutive containers. -/
def Budget (p k : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ x < k, f x < p+2*x) ∧ (∀ x y, x < y → y < k → f x < f y)

private theorem budget_close {f : ℕ → ℕ} (h : Budget (p+1) (k+1) f) (pos : f 0 ≠ 0) :
    Budget p (k+1) (fun x => f x - 1) ∧ (∀ x < k+1, 0 < f x) := by
  have l (x) (hx : x < k+1) : 0 < f x := by
    by_cases t : x = 0
    · subst x; omega
    exact lt_trans (by omega) (h.2 0 x (by omega) hx)
  exact ⟨⟨fun x hx => by have := h.1 x hx; have := l x hx; dsimp; omega,fun x y lt hy => by
    have := l x (lt.trans hy); have := h.2 x y lt hy; dsimp; omega⟩,l⟩

private theorem budget_open {f : ℕ → ℕ} (h : Budget (p+1) (k+1) f) :
    Budget (p+2) k (fun x => f (x+1) - 1) ∧ (∀ x < k, 0 < f (x+1)) := by
  have l (x) (hx : x < k) : 0 < f (x+1) := by
    have := h.2 0 (x+1) (by omega) (by omega)
    omega
  exact ⟨⟨fun x hx => by have := h.1 (x+1) (by omega); dsimp; omega,fun x y lt hy => by
    have := l x (lt.trans hy); have := h.2 (x+1) (y+1) (by omega) (by omega); dsimp; omega⟩,l⟩

/-- Classify by the first symbol, opening or closing. The recursion has
exactly the two branches of the binary forest recurrence. -/
theorem budget_code (p k : ℕ) :
    ∃ c : (ℕ → ℕ) → ℕ,
      (∀ f, Budget p k f → c f < forest 1 p k) ∧
      ∀ f g, Budget p k f → Budget p k g → c f = c g → ∀ x < k, f x = g x := by
  induction k generalizing p with
  | zero => exact ⟨fun _ => 0,by simp [forest],by simp⟩
  | succ k ih =>
    induction p with
    | zero =>
      have emp (f) (h : Budget 0 (k+1) f) : False := by simpa using h.1 0 (by omega)
      exact ⟨fun _ => 0,fun f h => (emp f h).elim,fun f _ h => (emp f h).elim⟩
    | succ p h =>
      obtain ⟨a,ab,ae⟩ := h
      obtain ⟨b,bb,be⟩ := ih (p+2)
      let u := fun (f : ℕ → ℕ) x => f x - 1
      let v := fun (f : ℕ → ℕ) x => f (x+1) - 1
      let t := forest 1 p (k+1)
      refine ⟨fun f => if f 0 = 0 then t + b (v f) else a (u f),?_,?_⟩
      · intro f hf
        rw [forest]
        dsimp only
        split
        · exact Nat.add_lt_add_left (bb _ (budget_open hf).1) _
        next e => exact (ab _ (budget_close hf e).1).trans_le (Nat.le_add_right _ _)
      intro f g hf hg eq x hx
      have o (f) (hf : Budget (p+1) (k+1) f) (e : f 0 ≠ 0) : a (u f) < t :=
        ab _ (budget_close hf e).1
      dsimp only at eq
      split at eq <;> split at eq
      · next h1 h2 =>
          cases x with
          | zero => exact h1.trans h2.symm
          | succ x =>
            have ex := be _ _ (budget_open hf).1 (budget_open hg).1
              (Nat.add_left_cancel eq) x (by omega)
            have := (budget_open hf).2 x (by omega)
            have := (budget_open hg).2 x (by omega)
            omega
      · next _ hg' => have := o g hg hg'; omega
      · next hf' _ => have := o f hf hf'; omega
      · next hf' hg' =>
          have ex := ae _ _ (budget_close hf hf').1 (budget_close hg hg').1 eq x hx
          have := (budget_close hf hf').2 x hx
          have := (budget_close hg hg').2 x hx
          omega

/-- Each pair gets a distinct slot in its free order. -/
def freeMap (D : Diagram n) (m k i : ℕ) (h : m+k ≤ n) : Fin k ↪ Fin (2*m+k) where
  toFun x := ⟨slot D m k i x.val, slot_lt D m i x.isLt⟩
  inj' := by
    intro x y he
    have hs : slot D m k i x.val = slot D m k i y.val := congrArg Fin.val he
    by_contra ne
    have hd := D.distinct (axis i) (m+x.val) (m+y.val)
      (by omega) (by omega) (by omega)
    rcases lt_or_gt_of_ne hd with lt|gt
    · exact (slot_mono x.isLt lt).ne hs
    exact (slot_mono y.isLt gt).ne hs.symm

private theorem free_size (m k : ℕ) :
    Fintype.card ((Fin k → Bool) × (Fin k ↪ Fin (2*m+k))) = stageCost m k := by
  simp [Fintype.card_prod,Fintype.card_embedding_eq,
    Nat.descFactorial_eq_factorial_mul_choose,stageCost]

theorem one_code (n m p k i : ℕ) :
    ∃ f : ∀ D : Diagram n, Block D m p k i → Fin (forest 1 p k * stageCost m k),
      ∀ D E h e, f D h = f E e → SameCode D E m p k i := by
  obtain ⟨c,hc,ce⟩ := budget_code p k
  have valid (D : Diagram n) (h : Block D m p k i) : Budget p k (token D m p i) :=
    ⟨fun _ => token_lt h,fun _ _ => token_mono h⟩
  let free := Fintype.equivFinOfCardEq (free_size m k)
  refine ⟨fun D h => finProdFinEquiv
    (⟨c (token D m p i),hc _ (valid D h)⟩,
      free (fun x => D.flip (m+x.val),freeMap D m k i (block_le h))),?_⟩
  intro D E h e eq
  obtain ⟨t,u⟩ := Prod.mk.inj (finProdFinEquiv.injective eq)
  obtain ⟨v,r⟩ := Prod.mk.inj (free.injective u)
  exact ⟨fun x hx => congrFun v ⟨x,hx⟩,
    fun x hx => congrArg (fun g : Fin k ↪ Fin (2*m+k) => (g ⟨x,hx⟩).val) r,
    ce _ _ (valid D h) (valid E e) (congrArg Fin.val t)⟩

/-- Combine encodings for disjoint size classes. Only coverage is required
because one class can be chosen whenever several are available. -/
private theorem sum_codes {α : Type} {t : ℕ} (P : α → Prop) (Q : ℕ → α → Prop)
    (R : α → α → Prop) (cost : ℕ → ℕ)
    (cover : ∀ x, P x → ∃ j < t, Q j x)
    (codes : ∀ j < t, ∃ f : ∀ x, Q j x → Fin (cost j),
      ∀ x y h e, f x h = f y e → R x y) :
    ∃ g : ∀ x, P x → Fin (∑ j ∈ range t, cost j),
      ∀ x y h e, g x h = g y e → R x y := by
  have hcard : Fintype.card (Σ j : Fin t, Fin (cost j.val)) = ∑ j ∈ range t, cost j := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Fin.sum_univ_eq_sum_range _ _
  let enc := Fintype.equivFinOfCardEq hcard
  choose f hf using fun j : Fin t => codes j j.isLt
  choose j hj hq using cover
  refine ⟨fun x h => enc ⟨⟨j x h,hj x h⟩,f _ x (hq x h)⟩,?_⟩
  intro x y h e eq
  obtain ⟨eq1,eq2⟩ := Sigma.mk.inj (enc.injective eq)
  have local_eq (a b : Fin t) (hx : Q a x) (hy : Q b y) (he : a = b)
      (same : HEq (f a x hx) (f b y hy)) : R x y := by
    subst b
    exact hf a x y hx hy (eq_of_heq same)
  exact local_eq _ _ _ _ eq1 eq2

/-- Initial parameters of a suffix of the stage sequence. -/
def Starts (D : Diagram n) (m p i : ℕ) : Prop :=
  prefixSize D i = m ∧ prevSize D i = p

/-- The code for the rest of the construction, starting after m pairs.
If two prefixes agree, equal codes force agreement on every pair. -/
theorem tail_code (n r m p i : ℕ) (hn : m+r = n) :
    ∃ f : ∀ D : Diagram n, Starts D m p i → Fin (stageCount m p r),
      ∀ D E h e, f D h = f E e → Agrees D E m → Agrees D E n := by
  induction r using Nat.strong_induction_on generalizing m p i with
  | ind r ih =>
    cases r with
    | zero =>
      rw [stageCount]
      exact ⟨fun _ _ => 0, fun _ _ _ _ _ a => by subst n; exact a⟩
    | succ r =>
      rw [stageCount]
      apply sum_codes _ (fun j D => Block D m p (j+1) i)
        (fun D E => Agrees D E m → Agrees D E n)
      · intro D h
        obtain ⟨k,pos,hh⟩ := width D h.1 (by omega)
        rw [h.2] at hh
        have := block_le hh
        obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
        exact ⟨j,by omega,hh⟩
      intro j hj
      obtain ⟨g,hg⟩ := one_code n m p (j+1) i
      obtain ⟨f,hf⟩ := ih (r-j) (by omega) (m+(j+1)) (j+1) (i+1) (by omega)
      have next (D : Diagram n) (h : Block D m p (j+1) i) :
          Starts D (m+(j+1)) (j+1) (i+1) := by
        refine ⟨h.total,?_⟩
        rw [prevSize,h.old,h.total]
        omega
      refine ⟨fun D h => finProdFinEquiv (g D h,f D (next D h)),?_⟩
      intro D E h e eq a
      obtain ⟨l,t⟩ := Prod.mk.inj (finProdFinEquiv.injective eq)
      exact hf D E _ _ t (extend h e a (hg D E _ _ l))

/-- Every linearly timed permutation admits an injective stage code. -/
theorem timed_le (n : ℕ) :
    Nat.card {w : Equiv.Perm (Fin (2*n)) // Timed w} ≤ stageCount 0 1 n := by
  choose D hD using fun w : {w : Equiv.Perm (Fin (2*n)) // Timed w} => timed_represents w.2
  obtain ⟨f,hf⟩ := tail_code n n 0 1 0 (by omega)
  have start (A : Diagram n) : Starts A 0 1 0 := by simp [Starts,prefixSize,prevSize]
  rw [← Nat.card_fin (stageCount 0 1 n)]
  apply Nat.card_le_card_of_injective (fun x => f (D x) (start _))
  intro x y eq
  exact Subtype.ext (determined (hf _ _ _ _ eq ⟨by simp,by simp,by simp⟩) (hD x) (hD y))

theorem timed_upper (n : ℕ) :
    (2*n+1) * Nat.card {w : Equiv.Perm (Fin (2*n)) // Timed w} ≤
      4^n * n.factorial * (3*n).choose n :=
  (Nat.mul_le_mul_left _ (timed_le n)).trans (stageCount_upper n)

end PetalUpper
