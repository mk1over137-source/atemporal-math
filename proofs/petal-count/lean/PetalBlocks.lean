/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed the Lean proof.
-/
import PetalPattern
import PetalSeries
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Rooted marked words and their oriented blocks

A root consists of one unmarked position edge and one unmarked height edge.
Double counting roots reduces the problem to words with a fixed cut in
each order. A monotone surjection labels their runs, and the lengths,
orientations and block permutation uniquely recover the word. The contraction
and pattern count from PetalPattern and the coefficients from PetalSeries
then give the unsigned summands of the cyclic recurrence.
-/

namespace PetalBlocks

open PetalCyclic PetalMarks Finset

noncomputable section

variable {N t : ℕ} [NeZero N]

/-- A permutation with a chosen set of position edges. -/
abbrev Mark (N : ℕ) := Σ _ : Equiv.Perm (Fin N), Finset (Fin N)

/-- A labelled sample with N-t marked edges, all initially legal. -/
def sample (N t : ℕ) [NeZero N] : Finset (Mark N) :=
  (winners N).sigma fun w => (available w).powersetCard (N-t)

theorem mem_sample {a : Mark N} :
    a ∈ sample N t ↔ Cancellable a.1 ∧ a.2 ⊆ available a.1 ∧ a.2.card = N-t := by
  simp only [sample,mem_sigma,mem_winners,mem_powersetCard]

theorem sample_size (N t : ℕ) [NeZero N] : #(sample N t) = marked N (N-t) := by
  simp only [sample,card_sigma,card_powersetCard,marked]

/-- The marked edge starting at i in position order starts at this height
when viewed in the positive height direction. -/
def height (w : Equiv.Perm (Fin N)) (i : Fin N) : Fin N :=
  if w (i+1) = w i + 1 then w i else w (i+1)

theorem height_inj (h : 3 ≤ N) (w : Equiv.Perm (Fin N)) :
    Set.InjOn (height w) ↑(available w) := by
  intro i hi j hj eq
  have a := (available_iff h).mp hi
  have b := (available_iff h).mp hj
  unfold height at eq
  unfold Adjacent at a b
  split at eq <;> split at eq
  · exact w.injective eq
  · next l r =>
      have s := w.injective (show w (i+1) = w j from l.trans
        (by rw [eq,← b.resolve_left r]))
      exact (twice_ne h i (by rw [s,← w.injective eq])).elim
  · next l r =>
      have s := w.injective (show w (j+1) = w i from r.trans
        (by rw [← eq,← a.resolve_left l]))
      exact (twice_ne h j (by rw [s,w.injective eq])).elim
  exact add_right_cancel (w.injective eq)

/-- The chosen labels are two unmarked edges, independently in each order. -/
def Root (a : Mark N) (p : Fin N × Fin N) : Prop :=
  p.1 ∉ a.2 ∧ p.2 ∉ a.2.image (height a.1)

private theorem root_count (h : 3 ≤ N) (ht : t ≤ N) {a : Mark N} (ha : a ∈ sample N t)
    [DecidablePred (Root a)] : #(bipartiteAbove Root univ a) = t^2 := by
  have he : bipartiteAbove Root univ a = a.2ᶜ ×ˢ (a.2.image (height a.1))ᶜ := by
    ext p
    simp [mem_bipartiteAbove,Root]
  obtain ⟨_,sub,s⟩ := mem_sample.mp ha
  have inj : Set.InjOn (height a.1) ↑a.2 := fun _ hx _ hy => height_inj h a.1 (sub hx) (sub hy)
  rw [he,card_product,card_compl,card_compl,card_image_of_injOn inj,Fintype.card_fin,s,
    Nat.sub_sub_self ht,sq]

private theorem turn_add (x y z a : Fin N) :
    turn x.val y.val z.val ↔ turn (x+a).val (y+a).val (z+a).val := by
  cases N with
  | zero => exact Fin.elim0 x
  | succ m =>
    by_cases e : y = x
    · subst y; unfold turn; omega
    by_cases f : z = x
    · subst z; unfold turn; omega
    rw [turn_iff_sub e f,turn_iff_sub (by simpa using e) (by simpa using f)]
    simp

private def moved (w : Equiv.Perm (Fin N)) (p : Fin N × Fin N) : Equiv.Perm (Fin N) :=
  ((Equiv.addRight p.1).symm.trans w).trans (Equiv.addRight p.2)

private theorem moved_at (w : Equiv.Perm (Fin N)) (p : Fin N × Fin N) (x) :
    moved w p (x+p.1) = w x + p.2 := by
  change (w ((Equiv.addRight p.1).symm ((Equiv.addRight p.1) x))) + p.2 = _
  rw [Equiv.symm_apply_apply]

private theorem moved_wins {w : Equiv.Perm (Fin N)} (hw : Cancellable w)
    (p : Fin N × Fin N) : Cancellable (moved w p) := by
  have r : Preserves (ranks w) (ranks (moved w p)) (Equiv.addRight p.1).toEmbedding univ := by
    intro i x _ y _ z _
    cases i
    · exact turn_add x y z _
    change turn (w x).val (w y).val (w z).val ↔
      turn (moved w p (x+p.1)).val (moved w p (y+p.1)).val (moved w p (z+p.1)).val
    rw [moved_at,moved_at,moved_at]
    exact turn_add _ _ _ _
  have hw' := map_wins r hw
  rwa [map_univ_equiv] at hw'

private theorem moved_height (w : Equiv.Perm (Fin N)) (p : Fin N × Fin N) (x) :
    height (moved w p) (x+p.1) = height w x + p.2 := by
  unfold height
  rw [show x+p.1+1 = x+1+p.1 by abel, moved_at, moved_at,
    show w x+p.2+1 = w x+1+p.2 by abel]
  simp only [add_left_inj]
  split <;> rfl

private def move (a : Mark N) (p : Fin N × Fin N) : Mark N :=
  ⟨moved a.1 p, a.2.image (· + p.1)⟩

private theorem move_back (a : Mark N) (p : Fin N × Fin N) : move (move a p) (-p) = a := by
  have w : moved (moved a.1 p) (-p) = a.1 := by
    apply Equiv.ext
    intro i
    have := moved_at (moved a.1 p) (-p) (i+p.1)
    simpa [moved_at] using this
  simp only [move,w,image_image,Function.comp_def,Prod.fst_neg,add_neg_cancel_right]
  rw [show (fun x : Fin N => x) = id from rfl,image_id]

private theorem move_column (h : 3 ≤ N) (a : Mark N) (p q : Fin N × Fin N)
    (ha : a ∈ sample N t) (r : Root a q) :
    move a p ∈ sample N t ∧ Root (move a p) (q+p) := by
  obtain ⟨hw,sub,card⟩ := mem_sample.mp ha
  refine ⟨mem_sample.mpr ⟨moved_wins hw _,?_,?_⟩,?_⟩
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    apply (available_iff h).mpr
    change Adjacent (moved a.1 p (x+p.1)) (moved a.1 p (x+p.1+1))
    rw [show x+p.1+1 = x+1+p.1 by abel,moved_at,moved_at]
    rcases (available_iff h).mp (sub hx) with l|l
    · exact .inl (by rw [l]; abel)
    exact .inr (by rw [l]; abel)
  · exact (card_image_of_injective _ (add_left_injective p.1)).trans card
  · simp only [Root,move,Prod.fst_add,Prod.snd_add,image_image,Function.comp_def,moved_height,
      mem_image,add_left_inj]
    simpa [Root] using r

open Classical in
/-- Label N-1 in each order is the cut edge. -/
def linear (N t : ℕ) [NeZero N] :=
  bipartiteBelow Root (sample N t) (-1,-1)

open Classical in
private theorem col_size (h : 3 ≤ N) (t : ℕ) (p : Fin N × Fin N) :
    #(bipartiteBelow Root (sample N t) p) = #(linear N t) := by
  let q : Fin N × Fin N := (-1,-1)
  have aux (u v : Fin N × Fin N) (a : Mark N)
      (ha : a ∈ bipartiteBelow Root (sample N t) u) :
      move a (v-u) ∈ bipartiteBelow Root (sample N t) v := by
    obtain ⟨s,r⟩ := (mem_bipartiteBelow _).mp ha
    apply (mem_bipartiteBelow _).mpr
    simpa using move_column h a (v-u) u s r
  exact card_bij' (fun a _ => move a (q-p)) (fun a _ => move a (p-q))
    (aux p q) (aux q p)
    (fun a _ => by rw [show p-q = -(q-p) by abel,move_back])
    (fun a _ => by rw [show q-p = -(p-q) by abel,move_back])

/-- Double rooting removes both cyclic offsets with no freeness assumption. -/
theorem double_root (h : 3 ≤ N) (ht : t ≤ N) :
    t^2 * marked N (N-t) = N^2 * #(linear N t) := by
  classical
  have eq := card_mul_eq_card_mul Root (fun _ ha => root_count h ht ha)
    (fun p _ => col_size h t p)
  rw [sample_size,card_univ,Fintype.card_prod,Fintype.card_fin,← sq,mul_comm _ (t^2)] at eq
  exact eq

private theorem last_iff (x : Fin N) : x ≠ -1 ↔ x.val+1 < N := by
  cases N with
  | zero => exact Fin.elim0 x
  | succ m =>
    rw [Ne,eq_neg_iff_add_eq_zero,← Fin.val_inj,Fin.val_add_one,Fin.val_zero]
    have := Fin.val_last m
    split <;> omega

/-- Linear adjacency in rank order. -/
def Near (x y : Fin N) : Prop := x.val+1 = y.val ∨ y.val+1 = x.val

theorem linear_edge (h : 3 ≤ N) (w : Equiv.Perm (Fin N)) (i : Fin N) :
    i ∈ available w ∧ height w i ≠ -1 ↔ Near (w i) (w (i+1)) := by
  rw [available_iff h]
  have rev : w (i+1) = w i + 1 → w i ≠ w (i+1) + 1 := by
    intro hu he
    exact twice_ne h (w i) (by rw [← hu,← he])
  unfold Adjacent height Near
  constructor
  · rintro ⟨eq,ne⟩
    split at ne
    next l =>
      exact .inl ((Fin.val_add_one_of_lt' ((last_iff _).mp ne)).symm.trans
        (congrArg Fin.val l.symm))
    next e =>
      exact .inr (((Fin.val_add_one_of_lt' ((last_iff _).mp ne)).symm).trans
        (congrArg Fin.val (eq.resolve_left e).symm))
  rintro (e|e)
  · have l : w (i+1) = w i + 1 := Fin.ext (by rw [Fin.val_add_one_of_lt' (by omega),e])
    rw [ite_eq_left l,last_iff]
    exact ⟨.inl l,by omega⟩
  have l : w i = w (i+1) + 1 := Fin.ext (by rw [Fin.val_add_one_of_lt' (by omega),e])
  rw [ite_eq_right (show ¬w (i+1) = w i + 1 from fun he => rev he l),last_iff]
  exact ⟨.inr l,by omega⟩

theorem mem_linear (h : 3 ≤ N) {a : Mark N} :
    a ∈ linear N t ↔ Cancellable a.1 ∧ a.2.card = N-t ∧
      ∀ i ∈ a.2, i.val+1 < N ∧ Near (a.1 i) (a.1 (i+1)) := by
  classical
  rw [linear,mem_bipartiteBelow,mem_sample]
  unfold Root
  simp only [← last_iff,← linear_edge h]
  constructor
  · rintro ⟨⟨w,sub,card⟩,x,y⟩
    exact ⟨w,card,fun i hi => ⟨fun e => x (e ▸ hi), sub hi, fun e => y
      (mem_image.mpr ⟨_,hi,e⟩)⟩⟩
  rintro ⟨w,card,l⟩
  exact ⟨⟨w,fun _ h' => (l _ h').2.1,card⟩,fun t => (l _ t).1 rfl,
    fun t => by obtain ⟨a,b,c⟩ := mem_image.mp t; exact (l _ b).2.2 c⟩

/-- The non-final positions of the fibres of a monotone surjection. -/
def mask (L : Fin N → Fin t) : Finset (Fin N) := {x | x.val+1 < N ∧ L x = L (x+1)}

theorem mem_mask {L : Fin N → Fin t} {x : Fin N} :
    x ∈ mask L ↔ x.val+1 < N ∧ L x = L (x+1) := by simp [mask]

variable {L G : Fin N → Fin t}

private theorem ends_lt (mono : Monotone L) {x y : Fin N} (hx : x ∉ mask L)
    (xy : x < y) : L x < L y := by
  have hx' : x.val+1 < N := by omega
  have l := Fin.val_add_one_of_lt' hx'
  exact lt_of_lt_of_le (lt_of_le_of_ne (mono (by omega : x ≤ x+1))
    (fun e => hx (mem_mask.mpr ⟨hx',e⟩))) (mono (by omega))

private theorem ends_inj (mono : Monotone L) :
    Set.InjOn L ↑((mask L)ᶜ) := by
  intro x hx y hy e
  rcases lt_trichotomy x y with lt|eq|gt
  · exact ((ends_lt mono (mem_compl.mp hx) lt).ne e).elim
  · exact eq
  exact ((ends_lt mono (mem_compl.mp hy) gt).ne e.symm).elim

private theorem ends_onto (onto : Function.Surjective L) (i : Fin t) :
    ∃ x ∈ (mask L)ᶜ, L x = i := by
  let S : Finset (Fin N) := {x | L x = i}
  obtain ⟨x,hx⟩ := onto i
  have ne : S.Nonempty := ⟨x,by simp [S,hx]⟩
  have eq := (mem_filter.mp (max'_mem S ne)).2
  refine ⟨_,mem_compl.mpr (fun e => ?_),eq⟩
  obtain ⟨lt,he⟩ := mem_mask.mp e
  have le := le_max' S (S.max' ne + 1) (mem_filter.mpr ⟨mem_univ _,he.symm.trans eq⟩)
  have := Fin.val_add_one_of_lt' lt
  omega

theorem mask_size (mono : Monotone L) (onto : Function.Surjective L) :
    #(mask L) = N-t := by
  have all : (mask L)ᶜ.image L = univ :=
    eq_univ_of_forall fun i => mem_image.mpr (ends_onto onto i)
  have eq := congrArg card all
  rw [card_image_of_injOn (ends_inj mono),card_univ,Fintype.card_fin] at eq
  have := card_add_card_compl (mask L)
  rw [Fintype.card_fin] at this
  omega

theorem label_rank (mono : Monotone L) (onto : Function.Surjective L)
    (x : Fin N) : #{y ∈ (mask L)ᶜ | y < x} = (L x).val := by
  let S : Finset (Fin N) := {y ∈ (mask L)ᶜ | y < x}
  have eq : S.image L = Iio (L x) := by
    ext z
    rw [mem_image,mem_Iio]
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨he,lt⟩ := mem_filter.mp hy
      exact ends_lt mono (mem_compl.mp he) lt
    intro lt
    obtain ⟨y,hy,rfl⟩ := ends_onto onto z
    exact ⟨y,mem_filter.mpr ⟨hy,lt_of_not_ge (fun le => lt.not_ge (mono le))⟩,rfl⟩
  have inj : Set.InjOn L ↑S := fun _ a _ b => ends_inj mono
    (mem_filter.mp a).1 (mem_filter.mp b).1
  exact (card_image_of_injOn inj).symm.trans ((congrArg card eq).trans (Fin.card_Iio _))

private theorem labels_exist (ht : t ≤ N) (M : Finset (Fin N)) (hc : #M = N-t)
    (hl : ∀ x ∈ M, x.val+1 < N) :
    ∃ L : Fin N → Fin t, Monotone L ∧ Function.Surjective L ∧ mask L = M := by
  have size : #Mᶜ = t := by rw [card_compl,Fintype.card_fin,hc,Nat.sub_sub_self ht]
  let B : Fin N → Finset (Fin N) := fun x => {y ∈ Mᶜ | y < x}
  have lt (x) : #(B x) < t := by
    let z : Fin N := ⟨N-1,by have := NeZero.pos N; omega⟩
    have eq : z.val = N-1 := rfl
    have nz : z ∈ Mᶜ := mem_compl.mpr (fun e => by have := hl z e; omega)
    have n : z ∉ B x := fun e => by have := (mem_filter.mp e).2; omega
    exact (card_lt_card ((ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨z,nz,n⟩))
      |>.trans_eq size
  let L := fun x => (⟨_,lt x⟩ : Fin t)
  have sub {x y} (le : x ≤ y) : B x ⊆ B y := fun _ a =>
    mem_filter.mpr ⟨(mem_filter.mp a).1,(mem_filter.mp a).2.trans_le le⟩
  have mono : Monotone L := fun _ _ le => card_le_card (sub le)
  have ma : mask L = M := by
    ext x
    rw [mem_mask]
    constructor
    · rintro ⟨hx,e⟩
      have lt' := Fin.val_add_one_of_lt' hx
      by_contra ne
      have sl := card_lt_card ((ssubset_iff_of_subset (sub (by omega : x ≤ x+1))).mpr
        ⟨x,mem_filter.mpr ⟨mem_compl.mpr ne,by omega⟩,by simp [B]⟩)
      exact (show L x < L (x+1) from sl).ne e
    intro hx
    have lx := Fin.val_add_one_of_lt' (hl x hx)
    refine ⟨hl x hx, Fin.ext (congrArg card (Subset.antisymm (sub (by omega : x ≤ x+1)) ?_))⟩
    intro y hy
    obtain ⟨he,lt'⟩ := mem_filter.mp hy
    have ne : y ≠ x := fun a => mem_compl.mp he (a.symm ▸ hx)
    exact mem_filter.mpr ⟨he,by omega⟩
  have eq := card_image_of_injOn (ends_inj mono)
  rw [ma,size] at eq
  have all := eq_univ_of_card (Mᶜ.image L) (by rw [eq,Fintype.card_fin])
  refine ⟨L,mono,?_,ma⟩
  intro i
  obtain ⟨x,_,e⟩ := mem_image.mp (show i ∈ Mᶜ.image L by rw [all];simp)
  exact ⟨x,e⟩

/-- Size of the block with the given index. -/
def lengthOf (L : Fin N → Fin t) (i : Fin t) := #{x | L x = i}

omit [NeZero N] in
theorem length_sum (L : Fin N → Fin t) : ∑ i, lengthOf L i = N := by
  simp only [lengthOf,card_filter]
  rw [sum_comm]
  simp

omit [NeZero N] in
private theorem lengths_exist (v : Fin t → ℕ) (pos : ∀ i, 0 < v i) (total : ∑ i, v i = N) :
    ∃ L : Fin N → Fin t, Monotone L ∧ Function.Surjective L ∧ lengthOf L = v := by
  let A := Σ i : Fin t, Fin (v i)
  have hcard : Fintype.card A = N := by simp [A,Fintype.card_sigma,total]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let f := fun i => (e i).1
  let p := (Tuple.sort f).trans e
  refine ⟨fun i => (p i).1,Tuple.monotone_sort f,?_,?_⟩
  · exact fun i => ⟨p.symm ⟨i,⟨0,pos i⟩⟩, by simp⟩
  funext i
  rw [lengthOf,card_filter]
  refine (Fintype.sum_equiv p _ (fun x => if x.1 = i then 1 else 0) (fun _ => rfl)).trans ?_
  rw [Fintype.sum_sigma,sum_eq_single i]
  · simp
  · intro b _ ne
    simp [ne]
  · simp

omit [NeZero N] in
private theorem length_le (a : Monotone L) (b : Monotone G) (e : lengthOf L = lengthOf G)
    (x : Fin N) : L x ≤ G x := by
  by_contra! gt
  let S := Iio (L x)
  have eq : #{y | L y ∈ S} = #{y | G y ∈ S} := by
    rw [← sum_card_fiberwise_eq_card_filter, ← sum_card_fiberwise_eq_card_filter]
    exact sum_congr rfl (fun i _ => congrFun e i)
  have sub : ({y | L y ∈ S} : Finset (Fin N)) ⊆ ({y | G y ∈ S} : Finset (Fin N)) := by
    intro y h
    have yx := mem_Iio.mp (mem_filter.mp h).2
    have yxl : y < x := lt_of_not_ge fun ge => yx.not_ge (a ge)
    exact mem_filter.mpr ⟨mem_univ _,mem_Iio.mpr ((b yxl.le).trans_lt gt)⟩
  have := card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨x,by simp [S,gt],by simp [S]⟩)
  omega

/-- The two order constraints, with true indicating a reversed block. -/
structure Describes (w : Equiv.Perm (Fin N)) (L : Fin N → Fin t) (σ : Equiv.Perm (Fin t))
    (d : Fin t → Bool) : Prop where
  sep : ∀ i j, σ (L i) < σ (L j) → w i < w j
  orient : ∀ i j, i < j → L i = L j → (w j < w i ↔ d (L i) = true)

variable {w v : Equiv.Perm (Fin N)} {σ τ : Equiv.Perm (Fin t)} {d e : Fin t → Bool}

omit [NeZero N] in
private theorem perm_ext (f g : Equiv.Perm (Fin N)) (cmp : ∀ x y, f x < f y ↔ g x < g y) :
    f = g := by
  apply Equiv.ext
  intro x
  have rank (p : Equiv.Perm (Fin N)) : #{y | p y < p x} = (p x).val := by
    have he : ({y | p y < p x} : Finset (Fin N)).image p = Iio (p x) := by
      ext z
      rw [mem_image,mem_Iio]
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact (mem_filter.mp hy).2
      intro l
      exact ⟨p.symm z,by simp [l],by simp⟩
    rw [← card_image_of_injective _ p.injective,he,Fin.card_Iio]
  apply Fin.ext
  rw [← rank f,← rank g]
  exact congrArg card (filter_congr (fun y _ => cmp y x))

omit [NeZero N] in
private theorem same_word (a : Describes w L σ d) (b : Describes v L σ d) : w = v := by
  apply perm_ext
  intro x y
  rcases lt_trichotomy (σ (L x)) (σ (L y)) with lt|eq|gt
  · exact iff_of_true (a.sep _ _ lt) (b.sep _ _ lt)
  · have h := σ.injective eq
    rcases lt_trichotomy x y with lt|rfl|gt
    · have := (a.orient x y lt h).trans (b.orient x y lt h).symm
      have := w.injective.ne lt.ne
      have := v.injective.ne lt.ne
      omega
    · simp
    exact (a.orient y x gt h.symm).trans (b.orient y x gt h.symm).symm
  exact iff_of_false (a.sep _ _ gt).not_gt (b.sep _ _ gt).not_gt

omit [NeZero N] in
private theorem same_order (onto : Function.Surjective L)
    (a : Describes w L σ d) (b : Describes w L τ e) : σ = τ := by
  apply perm_ext
  intro x y
  obtain ⟨i,rfl⟩ := onto x
  obtain ⟨j,rfl⟩ := onto y
  constructor
  · intro lt
    apply lt_of_not_ge
    intro le
    rcases le.eq_or_lt with eq|gt
    · exact lt.ne (congrArg σ (τ.injective eq.symm))
    exact (a.sep _ _ lt).not_gt (b.sep _ _ gt)
  intro lt
  apply lt_of_not_ge
  intro le
  rcases le.eq_or_lt with eq|gt
  · exact lt.ne (congrArg τ (σ.injective eq.symm))
  exact (b.sep _ _ lt).not_gt (a.sep _ _ gt)

omit [NeZero N] in
private theorem length_pos (onto : Function.Surjective L) (i : Fin t) : 0 < lengthOf L i := by
  obtain ⟨x,hx⟩ := onto i
  exact card_pos.mpr ⟨x,by simp [hx]⟩

omit [NeZero N] in
private theorem same_orientation (onto : Function.Surjective L)
    (a : Describes w L σ d) (b : Describes w L τ e)
    (sing : ∀ z, lengthOf L z = 1 → d z = false)
    (sing' : ∀ z, lengthOf L z = 1 → e z = false) : d = e := by
  funext z
  have p := length_pos onto z
  rcases Nat.eq_or_lt_of_le p with eq|lt
  · exact (sing z eq.symm).trans (sing' z eq.symm).symm
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp lt
  have a1 := (mem_filter.mp hi).2
  have a2 := (mem_filter.mp hj).2
  have aux (i j) (h : i < j) (u : L i = z) (v : L j = z) : d z = e z := by
    have := (a.orient i j h (u.trans v.symm)).symm.trans (b.orient i j h (u.trans v.symm))
    rw [u] at this
    exact Bool.eq_iff_iff.mpr this
  rcases lt_or_gt_of_ne ne with l|g
  · exact aux i j l a1 a2
  exact aux j i g a2 a1

omit [NeZero N] in
private theorem word_exists (L : Fin N → Fin t) (σ : Equiv.Perm (Fin t)) (d : Fin t → Bool) :
    ∃ w : Equiv.Perm (Fin N), Describes w L σ d := by
  let f := fun i => toLex (σ (L i),if d (L i) then N-i.val else i.val)
  let p := Tuple.sort f
  have cmp (x y : Fin N) (le : p.symm x ≤ p.symm y) : f x ≤ f y := by
    have he : f (p (p.symm x)) ≤ f (p (p.symm y)) := Tuple.monotone_sort f le
    simpa using he
  refine ⟨p.symm,?_,?_⟩
  · intro x y lt
    by_contra! le
    have := (Prod.Lex.toLex_le_toLex).mp (cmp _ _ le)
    simp only at this
    omega
  intro x y lt eq
  have sub (a b : Fin N) (ord : L a = L b) (le : p.symm a ≤ p.symm b) :
      (if d (L a) then N-a.val else a.val) ≤ (if d (L a) then N-b.val else b.val) := by
    have := (Prod.Lex.toLex_le_toLex).mp (cmp _ _ le)
    simpa [← ord] using this
  constructor
  · intro h
    have := sub y x eq.symm h.le
    rw [← eq] at this
    by_contra! ne
    rw [ite_eq_right ne, ite_eq_right ne] at this
    omega
  intro rev
  by_contra! le
  have := sub x y eq le
  rw [ite_eq_left rev,ite_eq_left rev] at this
  omega

omit [NeZero N] in
private theorem side (a : Describes w L σ d) {i j z : Fin N} (h : L i = L j)
    (out : z < i ∧ z < j ∨ i < z ∧ j < z) : w z < w i ↔ w z < w j := by
  rcases lt_trichotomy (σ (L z)) (σ (L i)) with lt|eq|gt
  · exact iff_of_true (a.sep _ _ lt) (a.sep _ _ (h ▸ lt))
  · have e := σ.injective eq
    rcases out with ⟨p,q⟩|⟨p,q⟩
    · have := (a.orient z i p e).trans (a.orient z j q (e.trans h)).symm
      have := w.injective.ne p.ne
      have := w.injective.ne q.ne
      omega
    rw [a.orient i z p e.symm,a.orient j z q (e.trans h).symm,h]
  exact iff_of_false (a.sep _ _ gt).not_gt (a.sep _ _ (h ▸ gt)).not_gt

private theorem adjacent (a : Describes w L σ d)
    (i : Fin N) (hi : i ∈ mask L) : Near (w i) (w (i+1)) := by
  obtain ⟨l,e⟩ := mem_mask.mp hi
  have g := Fin.val_add_one_of_lt' l
  have ne := w.injective.ne (by omega : i ≠ i+1)
  by_contra f
  unfold Near at f
  let x : Fin N := ⟨min (w i).val (w (i+1)).val + 1,by omega⟩
  obtain ⟨z,hz⟩ := w.surjective x
  have zval : (w z).val = min (w i).val (w (i+1)).val + 1 := congrArg Fin.val hz
  have zi : z ≠ i := by intro he; subst z; omega
  have zj : z ≠ i+1 := by intro he; subst z; omega
  have cmp := side a e (by omega : z < i ∧ z < i+1 ∨ i < z ∧ i+1 < z)
  omega

open PetalPattern PetalSeries

/-- A binary orientation and positive length in each position block, and
an order of the height blocks whose odd subpattern reduces. -/
abbrev Code (N t : ℕ) := Σ S : Finset (Fin t), Runs N t S ×
  {σ : Equiv.Perm (Fin t) // Cancellable (Pattern S σ)}

/-- The run lengths, orientation flags and block order agree with the word
and its chosen marked position edges. -/
def Represents (a : Mark N) (c : Code N t) : Prop :=
  ∃ L : Fin N → Fin t, Monotone L ∧ Function.Surjective L ∧ mask L = a.2 ∧
    lengthOf L = c.2.1.val.1 ∧ Describes a.1 L c.2.2.val c.2.1.val.2

private theorem same_mask (a : Monotone L) (b : Monotone G)
    (u : Function.Surjective L) (v : Function.Surjective G) (e : mask L = mask G) :
    L = G := by
  funext x
  apply Fin.ext
  rw [← label_rank a u, ← label_rank b v,e]

theorem code_unique {a : Mark N} {c c' : Code N t}
    (r : Represents a c) (s : Represents a c') : c = c' := by
  rcases c with ⟨S,⟨⟨ℓ,d⟩,hf,_⟩,⟨σ,hσ⟩⟩
  rcases c' with ⟨T,⟨⟨b,e⟩,hg,_⟩,⟨τ,hτ⟩⟩
  obtain ⟨L,m,u,ma,len,desc⟩ := r
  obtain ⟨G,n,v,mb,len',desc'⟩ := s
  have eq := same_mask m n u v (ma.trans mb.symm)
  subst G
  change lengthOf L = ℓ at len
  change lengthOf L = b at len'
  subst ℓ b
  have eqs : S = T := by
    ext i
    exact (hf i).2.1.symm.trans (hg i).2.1
  have eqσ : σ = τ := same_order u desc desc'
  have eqd : d = e := same_orientation u desc desc' (fun i => (hf i).2.2) (fun i => (hg i).2.2)
  subst T τ e
  rfl

theorem word_unique {a a' : Mark N} {c : Code N t}
    (r : Represents a c) (s : Represents a' c) : a = a' := by
  obtain ⟨L,m,_,ma,len,desc⟩ := r
  obtain ⟨G,n,_,mb,len',desc'⟩ := s
  have eq : L = G := funext fun x =>
    le_antisymm (length_le m n (len.trans len'.symm) x)
      (length_le n m (len'.trans len.symm) x)
  subst G
  exact Sigma.ext (same_word desc desc') (heq_of_eq (ma.symm.trans mb))

theorem decode (h : 3 ≤ N) (c : Code N t) : ∃ a ∈ linear N t, Represents a c := by
  obtain ⟨L,m,u,eq⟩ := lengths_exist c.2.1.val.1 (fun i => (c.2.1.property.1 i).1)
    c.2.1.property.2
  obtain ⟨w,dw⟩ := word_exists L c.2.2.val c.2.1.val.2
  refine ⟨⟨w,mask L⟩, (mem_linear h).mpr ⟨?_,mask_size m u,
    fun i hi => ⟨(mem_mask.mp hi).1,adjacent dw i hi⟩⟩,L,m,u,rfl,eq,dw⟩
  have odd (i) : Odd (lengthOf L i) ↔ i ∈ c.1 := by
    rw [eq]
    exact (c.2.1.property.1 i).2.1
  apply (PetalPattern.contract w L c.2.2.val c.1 m u odd _ dw.sep).mpr c.2.2.property
  exact fun i lt e => ((linear_edge h w i).mpr
    (adjacent dw i (mem_mask.mpr ⟨lt,e⟩))).1

theorem encode (h : 3 ≤ N) (ht : t ≤ N) {a : Mark N} (ha : a ∈ linear N t) :
    ∃ c : Code N t, Represents a c := by
  obtain ⟨hw,hcard,l⟩ := (mem_linear h).mp ha
  obtain ⟨L,m,u,ma⟩ := labels_exist ht a.2 hcard (fun x hx => (l x hx).1)
  have adj (i) (lt : i.val+1 < N) (eq : L i = L (i+1)) :
      Near (a.1 i) (a.1 (i+1)) :=
    (l i (ma ▸ mem_mask.mpr ⟨lt,eq⟩)).2
  obtain ⟨σ,d,sep,ori,sing⟩ := PetalPattern.extract h a.1 L m u adj
  let S : Finset (Fin t) := {i | Odd (lengthOf L i)}
  have odd (i) : Odd (lengthOf L i) ↔ i ∈ S := by simp [S]
  have ok := (PetalPattern.contract a.1 L σ S m u odd
    (fun i lt e => ((linear_edge h a.1 i).mpr (adj i lt e)).1) sep).mp hw
  let z : Runs N t S := ⟨(lengthOf L,d),
    fun i => ⟨length_pos u i,odd i,sing i⟩,length_sum L⟩
  exact ⟨⟨S,z,⟨σ,ok⟩⟩,L,m,u,ma,rfl,sep,ori⟩

/-- Choosing an encoding gives a bijection since the root condition
fixes both cuts and singletons have one admissible orientation. -/
def blockEquiv (h : 3 ≤ N) (ht : t ≤ N) : ↥(linear N t) ≃ Code N t :=
  let f := fun x : ↥(linear N t) => (encode h ht x.property).choose
  let g := fun c : Code N t => (⟨_,(decode h c).choose_spec.1⟩ : ↥(linear N t))
  { toFun := f
    invFun := g
    left_inv := fun x => Subtype.ext (word_unique (decode h (f x)).choose_spec.2
      (encode h ht x.property).choose_spec)
    right_inv := fun c => code_unique (encode h ht (g c).property).choose_spec
      (decode h c).choose_spec.2 }

private theorem even_zero (s : ℕ) (h : ¬Odd s) : F s = 0 := by
  classical
  rw [F_card,Nat.card_eq_fintype_card,Fintype.card_eq_zero_iff]
  refine ⟨fun w => h ⟨s/2,?_⟩⟩
  have := wins_size w.property
  simpa using this

omit [NeZero N] in
theorem code_count (N : ℕ) (ht : 0 < t) :
    Nat.card (Code N t) = ∑ s ∈ range (t+1), if Odd s then
      t.choose s * (t.factorial / s.factorial) * F s * coeffRun N t s else 0 := by
  classical
  let (S : Finset (Fin t)) : Finite (Runs N t S) := coeff_finite N t S
  rw [Code,Nat.card_sigma]
  let g := fun s => coeffRun N t s * (t.factorial / s.factorial * F s)
  have he := sum_powerset_apply_card g (x := (univ : Finset (Fin t)))
  rw [powerset_univ,card_univ,Fintype.card_fin] at he
  simp only [Nat.card_prod, coeff_count N t ht, pattern_count]
  refine he.trans (sum_congr rfl fun s _ => ?_)
  simp only [smul_eq_mul,g]
  split
  · ac_rfl
  next e => rw [even_zero _ e]; simp

/-- Exact count for the N-t marked position edges. Clearing the factor
t² keeps the inclusion-exclusion summands in the natural numbers. -/
theorem marked_blocks (N t : ℕ) [NeZero N] (h : 3 ≤ N) (ht : 0 < t) (hle : t ≤ N) :
    t^2 * marked N (N-t) = N^2 * ∑ s ∈ range (t+1), if Odd s then
      t.choose s * (t.factorial / s.factorial) * F s * coeffRun N t s else 0 := by
  rw [double_root h hle, ← code_count N ht, ← Nat.card_congr (blockEquiv h hle),
    Nat.card_eq_fintype_card,Fintype.card_coe]

end

end PetalBlocks
