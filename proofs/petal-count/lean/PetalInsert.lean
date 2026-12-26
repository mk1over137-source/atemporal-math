/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed the Lean proof.
-/
import PetalRepair
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.WellFounded
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import PetalTimed
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Recovering an insertion in Theorem 26

A layout interleaves d ordered pairs of consecutive ranks with s old entries.
A configuration specifies both layouts and the old permutation. The rank
orders on the blocks and on the old entries fix their labels. This lets
us recover the entire configuration from the new permutation even when
many blocks occupy one gap.
-/

namespace PetalInsert

open PetalRepair Finset

/-- Entries of a layer, including the endpoints of each inserted block. -/
abbrev Entry (d s : ℕ) := (Fin d × Bool) ⊕ Fin s

/-- The object containing a given entry. -/
def owner {d s : ℕ} : Entry d s → Obj d s
  | .inl (i, _) => .inl i
  | .inr j => .inr j

/-- One order after inserting d blocks in the gaps of s old ranks. -/
structure Layout (d s n : ℕ) where
  /-- Rank of each entry in the new order. -/
  slot : Entry d s ≃ Fin n
  next : ∀ i, (slot (.inl (i, false))).val + 1 = (slot (.inl (i, true))).val
  blocks : StrictMono fun i => slot (.inl (i, false))
  old : StrictMono fun j => slot (.inr j)

variable {d s n : ℕ}

namespace Layout

variable (L : Layout d s n) (ρ : Equiv.Perm (Fin s))

/-- Smallest rank in each interval, with old labels permuted by ρ. -/
def left : Obj d s → Entry d s
  | .inl i => .inl (i, false)
  | .inr j => .inr (ρ j)

/-- Largest rank in each interval, with old labels permuted by ρ. -/
def right : Obj d s → Entry d s
  | .inl i => .inl (i, true)
  | .inr j => .inr (ρ j)

private lemma short (x : Obj d s) :
    (L.slot (left ρ x)).val ≤ (L.slot (right ρ x)).val ∧
    (L.slot (right ρ x)).val ≤ (L.slot (left ρ x)).val + 1 := by
  cases x with
  | inl i => simp [left, right, ← L.next]
  | inr => simp [left, right]

private lemma endpoints {x y : Obj d s} (h : x ≠ y) :
    left ρ x ≠ left ρ y ∧ left ρ x ≠ right ρ y := by
  cases x <;> cases y <;> simp_all [left, right]

/-- Disjoint ordered intervals for the transposition bound. -/
def place : Placement d s where
  lo x := (L.slot (left ρ x)).val
  hi x := (L.slot (right ρ x)).val
  valid x := (L.short ρ x).1
  sep := by
    intro x y h
    have h₁ := L.short ρ x
    have h₂ := L.short ρ y
    have h₃ := L.slot.injective.ne (endpoints ρ h).1
    have h₄ := L.slot.injective.ne (endpoints ρ h).2
    have h₅ := L.slot.injective.ne (endpoints ρ h.symm).2
    omega

private lemma at_entry (x : Entry d s) :
    (L.place (Equiv.refl _)).holds (owner x) (L.slot x).val := by
  rcases x with ⟨i, b⟩ | j
  · cases b <;> simp [Placement.holds, place, left, right, owner, ← L.next]
  · simp [Placement.holds, place, left, right, owner]

private lemma other_old {M : Layout d s n}
    (h : ∀ i b, L.slot (.inl (i, b)) = M.slot (.inl (i, b))) (j : Fin s) :
    L.slot (.inr j) ∈ Set.range (fun k => M.slot (.inr k)) := by
  obtain ⟨⟨i, b⟩ | k, e⟩ := M.slot.surjective (L.slot (.inr j))
  · rw [← h] at e
    cases L.slot.injective e
  · exact ⟨k, e⟩

/-- The rank set of the left endpoints determines the entire layout. -/
theorem determined {M : Layout d s n}
    (h : Set.range (fun i => L.slot (.inl (i, false))) =
      Set.range (fun i => M.slot (.inl (i, false)))) : L = M := by
  have hl := (L.blocks.range_inj_of_wellFoundedLT M.blocks).mp h
  have hb : ∀ i b, L.slot (.inl (i, b)) = M.slot (.inl (i, b)) := by
    intro i b
    cases b
    · exact congrFun hl i
    · exact Fin.ext (by rw [← L.next, ← M.next, congrFun hl i])
  have ho := (L.old.range_inj_of_wellFoundedLT M.old).mp
    (Set.Subset.antisymm (Set.range_subset_iff.mpr (L.other_old hb))
      (Set.range_subset_iff.mpr (M.other_old (fun i b => (hb i b).symm))))
  have eq : L.slot = M.slot := by
    ext x : 1
    rcases x with ⟨i, b⟩ | j
    · exact hb i b
    · exact congrFun ho j
  cases L
  cases M
  congr

end Layout

/-- Linear adjacency at the current size. -/
def Adj (a b : Fin n) : Prop := a.val + 1 = b.val ∨ b.val + 1 = a.val

/-- A configuration records the gap occupancies in both orders and the
permutation on the residual entries. -/
structure Config (d s n : ℕ) where
  /-- The position layout. -/
  P : Layout d s n
  /-- The height layout. -/
  H : Layout d s n
  /-- Heights of old entries relative to one another. -/
  residual : Equiv.Perm (Fin s)

namespace Config

variable (C : Config d s n)

/-- No old pair survives the insertion as an available pair. -/
def Blocked : Prop :=
  ∀ j k, Adj (C.P.slot (.inr j)) (C.P.slot (.inr k)) →
    ¬ Adj (C.H.slot (.inr (C.residual j))) (C.H.slot (.inr (C.residual k)))

/-- Simultaneous adjacency of distinct objects involving a new block is forbidden. -/
def Good (π : Equiv.Perm (Fin d)) : Prop :=
  bad (C.P.place (Equiv.refl _)).frame (C.H.place C.residual).frame π = ∅

/-- Flip the endpoints when the orientation bit is true. -/
private def orient (b : Bool) : Equiv.Perm Bool where
  toFun a := a ^^ b
  invFun a := a ^^ b
  left_inv a := by cases a <;> cases b <;> rfl
  right_inv a := by cases a <;> cases b <;> rfl

variable (π : Equiv.Perm (Fin d)) (ε : Fin d → Bool)

/-- Action on entries before indexing by positions and heights. -/
def shuffle : Equiv.Perm (Entry d s) :=
  Equiv.sumCongr (Equiv.prodShear π fun i => orient (ε i)) C.residual

/-- Permutation obtained by adding the new layer. -/
def word : Equiv.Perm (Fin n) := C.P.slot.symm.trans ((C.shuffle π ε).trans C.H.slot)

theorem read (x : Entry d s) :
    C.word π ε (C.P.slot x) = C.H.slot (C.shuffle π ε x) := by
  simp [word]

private lemma at_height (x : Entry d s) :
    (C.H.place C.residual).holds (assign π (owner x)) (C.word π ε (C.P.slot x)).val := by
  rw [read]
  rcases x with ⟨i,b⟩ | j
  · change (C.H.place C.residual).holds (.inl (π i))
      (C.H.slot (.inl (π i, b ^^ ε i))).val
    cases (b ^^ ε i) <;>
      simp [Placement.holds, Layout.place, Layout.left, Layout.right, ← C.H.next]
  · exact ⟨le_rfl, le_rfl⟩

private lemma same_owner (hb : C.Blocked) (hg : C.Good π) {x y : Entry d s}
    (h : Adj (C.P.slot x) (C.P.slot y))
    (hw : Adj (C.word π ε (C.P.slot x)) (C.word π ε (C.P.slot y))) :
    owner x = owner y := by
  by_contra hn
  have hx := C.P.at_entry x
  have hy := C.P.at_entry y
  have hx' := C.at_height π ε x
  have hy' := C.at_height π ε y
  cases x with
  | inl a =>
    exact no_extra _ _ hg (i := a.1) hn hx hy hx' hy' h hw
  | inr j =>
    cases y with
    | inl b =>
      exact no_extra _ _ hg (i := b.1) (Ne.symm hn) hy hx hy' hx' (Or.symm h) (Or.symm hw)
    | inr k =>
      rw [read, read] at hw
      exact hb j k h hw

/-- Every allowable deletion starts at the left endpoint of an inserted
block, and ends at the right endpoint of the same block. -/
theorem forced (hb : C.Blocked) (hg : C.Good π) {a b : Fin n}
    (h : a.val + 1 = b.val) (hw : Adj (C.word π ε a) (C.word π ε b)) :
    ∃ i, a = C.P.slot (.inl (i, false)) ∧ b = C.P.slot (.inl (i, true)) := by
  obtain ⟨x, rfl⟩ := C.P.slot.surjective a
  obtain ⟨y, rfl⟩ := C.P.slot.surjective b
  have ho := C.same_owner π ε hb hg (.inl h) hw
  rcases x with ⟨i,p⟩ | j <;> rcases y with ⟨l,q⟩ | k <;> simp [owner] at ho
  · subst l
    refine ⟨i, ?_⟩
    have := C.P.next i
    cases p <;> cases q <;> first | exact ⟨rfl, rfl⟩ | omega
  · subst k
    omega

/-- Each newly inserted block is available in both orders. -/
theorem available (i : Fin d) :
    Adj (C.word π ε (C.P.slot (.inl (i, false))))
      (C.word π ε (C.P.slot (.inl (i, true)))) := by
  rw [read, read]
  change Adj (C.H.slot (.inl (π i, false ^^ ε i))) (C.H.slot (.inl (π i, true ^^ ε i)))
  cases (ε i)
  · exact Or.inl (C.H.next _)
  · exact Or.inr (C.H.next _)
end Config

/-- First endpoints of all currently available pairs, in the position order. -/
def starts (w : Equiv.Perm (Fin n)) : Set (Fin n) :=
  {a | ∃ b, a.val + 1 = b.val ∧ Adj (w a) (w b)}

namespace Config

variable (C : Config d s n) (π : Equiv.Perm (Fin d)) (ε : Fin d → Bool)

theorem positions (hb : C.Blocked) (hg : C.Good π) :
    starts (C.word π ε) = Set.range (fun i => C.P.slot (.inl (i, false))) := by
  ext a
  constructor
  · rintro ⟨b, hab, hw⟩
    obtain ⟨i, hi, -⟩ := C.forced π ε hb hg hab hw
    exact ⟨i, hi.symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, C.P.next i, C.available π ε i⟩

private lemma height_of_pair (i : Fin d) :
    let a := C.word π ε (C.P.slot (.inl (i, false)))
    let b := C.word π ε (C.P.slot (.inl (i, true)))
    min a b = C.H.slot (.inl (π i, false)) ∧ max a b = C.H.slot (.inl (π i, true)) := by
  dsimp only
  rw [read, read]
  let z (b : Bool) := C.H.slot (.inl (π i, b))
  have h : z false ≤ z true := Fin.le_def.mpr (Nat.le_trans (Nat.le_succ _) (Nat.le_of_eq (C.H.next (π i))))
  change min (z (false ^^ ε i)) (z (true ^^ ε i)) = z false ∧
    max (z (false ^^ ε i)) (z (true ^^ ε i)) = z true
  cases ε i
  · exact ⟨min_eq_left h, max_eq_right h⟩
  · exact ⟨min_eq_right h, max_eq_left h⟩

private lemma height_subset (hb : C.Blocked) (hg : C.Good π) :
    starts (C.word π ε).symm ⊆ Set.range (fun i => C.H.slot (.inl (i, false))) := by
  rintro a ⟨b, h, hw⟩
  have mn : min a b = a := min_eq_left (by omega)
  have h' : Adj (C.word π ε ((C.word π ε).symm a))
      (C.word π ε ((C.word π ε).symm b)) := by
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact Or.inl h
  rcases hw with hab | hba
  · obtain ⟨i, ha, hb'⟩ := C.forced π ε hb hg hab h'
    have hi := (C.height_of_pair π ε i).1
    rw [← ha, ← hb', Equiv.apply_symm_apply, Equiv.apply_symm_apply, mn] at hi
    exact ⟨π i, hi.symm⟩
  · obtain ⟨i, hb', ha⟩ := C.forced π ε hb hg hba (Or.symm h')
    have hi := (C.height_of_pair π ε i).1
    rw [← ha, ← hb', Equiv.apply_symm_apply, Equiv.apply_symm_apply, min_comm, mn] at hi
    exact ⟨π i, hi.symm⟩

theorem heights (hb : C.Blocked) (hg : C.Good π) :
    starts (C.word π ε).symm = Set.range (fun i => C.H.slot (.inl (i, false))) := by
  refine Set.Subset.antisymm (C.height_subset π ε hb hg) (Set.range_subset_iff.mpr ?_)
  intro j
  obtain ⟨i, rfl⟩ := π.surjective j
  refine ⟨_, C.H.next _, ?_⟩
  have h := C.height_of_pair π ε i
  dsimp only at h
  rw [← h.1, ← h.2]
  rcases le_total (C.word π ε (C.P.slot (.inl (i, false))))
      (C.word π ε (C.P.slot (.inl (i, true)))) with l | l
  · rw [min_eq_left l, max_eq_right l, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact Or.inl (C.P.next _)
  · rw [min_eq_right l, max_eq_left l, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact Or.inr (C.P.next _)

/-- From the word recover both layouts, the old permutation, the block
bijection and the orientation bits. -/
theorem recover (hb : C.Blocked) (hg : C.Good π) {D : Config d s n}
    {σ : Equiv.Perm (Fin d)} {δ : Fin d → Bool} (hb' : D.Blocked) (hg' : D.Good σ)
    (h : C.word π ε = D.word σ δ) : C = D ∧ π = σ ∧ ε = δ := by
  have hp : C.P = D.P := C.P.determined (by
    rw [← C.positions π ε hb hg, h, D.positions σ δ hb' hg'])
  have hh : C.H = D.H := C.H.determined (by
    rw [← C.heights π ε hb hg, h, D.heights σ δ hb' hg'])
  have eq (x : Entry d s) : C.shuffle π ε x = D.shuffle σ δ x := by
    apply D.H.slot.injective
    rw [← hh, ← C.read, hp, h, D.read, hh]
  have hr : C.residual = D.residual := by
    apply Equiv.ext
    intro j
    exact Sum.inr.inj (eq (.inr j))
  have ha (i : Fin d) : (π i, ε i) = (σ i, δ i) := by
    have e : (π i, false ^^ ε i) = (σ i, false ^^ δ i) :=
      Sum.inl.inj (eq (.inl (i, false)))
    simpa using e
  refine ⟨?_, Equiv.ext fun i => congrArg Prod.fst (ha i), funext fun i => congrArg Prod.snd (ha i)⟩
  cases C
  cases D
  congr

end Config

open PetalUpper

variable {r : ℕ}

/-- Label the new deletions first, followed by all old deletions. -/
private def times (d r : ℕ) : ((Fin d × Bool) ⊕ (Fin r × Bool)) ≃ Fin (r+d) × Bool :=
  (Equiv.sumProdDistrib (Fin d) (Fin r) Bool).symm.trans
    (Equiv.prodCongr (finSumFinEquiv.trans (finCongr (Nat.add_comm d r))) (Equiv.refl _))

private theorem ordered_insert
    (L : Layout d (2*r) (2*(r+d))) {e : Fin r × Bool ≃ Fin (2*r)}
    (he : Ordered e) (t : Fin (r+d) × Bool ≃ Fin (2*(r+d)))
    (hnew : ∀ i, Adj (t (times d r (.inl (i,false)))) (t (times d r (.inl (i,true)))))
    (hold : ∀ x, t (times d r (.inr x)) = L.slot (.inr (e x))) : Ordered t := by
  intro x y h₁ h₂
  obtain ⟨⟨i,b⟩ | ⟨i,b⟩, rfl⟩ := (times d r).surjective x
  · change t y < t (times d r (.inl (i,!b))) at h₂
    have h := hnew i
    unfold Adj at h
    cases b <;> simp only [Bool.not_false, Bool.not_true] at h₂ <;> omega
  change t y < t (times d r (.inr (i,!b))) at h₂
  obtain ⟨⟨j,c⟩ | ⟨j,c⟩, rfl⟩ := (times d r).surjective y
  · change (j.castAdd r).cast (Nat.add_comm d r) <
      (i.natAdd d).cast (Nat.add_comm d r)
    simp only [Fin.lt_def, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
    omega
  · rw [hold, hold] at h₁ h₂
    have h := he (i,b) (j,c) (L.old.lt_iff_lt.mp h₁) (L.old.lt_iff_lt.mp h₂)
    change (j.natAdd d).cast (Nat.add_comm d r) < (i.natAdd d).cast (Nat.add_comm d r)
    simp only [Fin.lt_def, Fin.val_cast, Fin.val_natAdd]
    exact Nat.add_lt_add_left (show j.val < i.val from h) d

/-- Insertion extends any legal order for the residual permutation. -/
theorem Config.timed (C : Config d (2*r) (2*(r+d))) (π : Equiv.Perm (Fin d))
    (ε : Fin d → Bool) (ht : Timed C.residual) : Timed (C.word π ε) := by
  obtain ⟨e,hp,hh⟩ := ht
  let t := (times d r).symm.trans ((Equiv.sumCongr (Equiv.refl _) e).trans C.P.slot)
  have ht' x : t (times d r x) = C.P.slot (Equiv.sumCongr (Equiv.refl _) e x) := by
    simp [t]
  refine ⟨t, ordered_insert C.P hp t ?_ ?_, ordered_insert C.H hh (t.trans (C.word π ε)) ?_ ?_⟩
  · intro i
    rw [ht', ht']
    exact Or.inl (C.P.next i)
  · intro x
    exact ht' (.inr x)
  · intro i
    rw [Equiv.trans_apply t, Equiv.trans_apply t, ht', ht']
    exact C.available π ε i
  · intro x
    rw [Equiv.trans_apply, ht', C.read]
    rfl

/-- All available adjacent pairs are disjoint and there are exactly d of them. -/
def DisjointStarts (w : Equiv.Perm (Fin n)) (d : ℕ) : Prop :=
  ∃ f : Fin d → Fin n, StrictMono f ∧ starts w = Set.range f ∧
    ∀ i j, (f i).val + 1 ≠ (f j).val

/-- We need disjointness only in the current layer. Earlier layers can
come from any timed reduction. -/
noncomputable def layerWords (r a : ℕ) : Finset (Equiv.Perm (Fin (2*r))) := by
  classical
  exact univ.filter fun w => Timed w ∧ DisjointStarts w a ∧ DisjointStarts w.symm a

/-- Number of distinct timed words with disjoint available pairs. -/
noncomputable def count (r a : ℕ) : ℕ := #(layerWords r a)

theorem mem_layerWords {a : ℕ} {w : Equiv.Perm (Fin (2*r))} :
    w ∈ layerWords r a ↔ Timed w ∧ DisjointStarts w a ∧ DisjointStarts w.symm a := by
  simp [layerWords]

private lemma Layout.disjoint_starts (L : Layout d s n) {w : Equiv.Perm (Fin n)}
    (hs : starts w = Set.range (fun i => L.slot (.inl (i, false)))) :
    DisjointStarts w d := by
  refine ⟨_, L.blocks, hs, ?_⟩
  intro i j h
  rw [L.next] at h
  cases L.slot.injective (Fin.ext h)

theorem Config.mem_layerWords (C : Config d (2*r) (2*(r+d)))
    {π : Equiv.Perm (Fin d)} (ε : Fin d → Bool)
    (ht : Timed C.residual) (hb : C.Blocked) (hg : C.Good π) :
    C.word π ε ∈ layerWords (r+d) d :=
  PetalInsert.mem_layerWords.mpr ⟨C.timed π ε ht,
    C.P.disjoint_starts (C.positions π ε hb hg), C.H.disjoint_starts (C.heights π ε hb hg)⟩

/-- Legal choices for the insertion, including all orientations. -/
private def choices (C : Config d s n) :
    Finset (Equiv.Perm (Fin d) × (Fin d → Bool)) :=
  (univ.filter fun π =>
    bad (C.P.place (Equiv.refl _)).frame (C.H.place C.residual).frame π = ∅) ×ˢ univ

private lemma choices_bound (C : Config d s n) (hd : 12 ≤ d) :
    2^d * d.factorial ≤ #(choices C) * d^25 := by
  let f := #{π : Equiv.Perm (Fin d) |
    bad (C.P.place (Equiv.refl _)).frame (C.H.place C.residual).frame π = ∅}
  have h : d.factorial ≤ 2 * d^24 * f := many_good _ _ hd
  have hc : #(choices C) = f * 2^d := by simp [choices, f]
  rw [hc]
  calc
    _ ≤ 2^d * (2 * d^24 * f) := Nat.mul_le_mul_left _ h
    _ ≤ 2^d * (d * d^24 * f) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
    _ = _ := by ring

private lemma choice_good {C : Config d s n} {x : Equiv.Perm (Fin d) × (Fin d → Bool)}
    (hx : x ∈ choices C) : C.Good x.1 :=
  (mem_filter.mp (mem_product.mp hx).1).2

/-- Count over any finite family of configurations. Disjointness between
different residual permutations and gap lists follows from recovery. -/
theorem count_configs (S : Finset (Config d (2*r) (2*(r+d)))) (hd : 12 ≤ d)
    (h : ∀ C ∈ S, Timed C.residual ∧ C.Blocked) :
    #S * (2^d * d.factorial) ≤ count (r+d) d * d^25 := by
  let insertWord (x : Σ _ : Config d (2*r) (2*(r+d)), Equiv.Perm (Fin d) × (Fin d → Bool)) :=
    x.1.word x.2.1 x.2.2
  have inject : #(S.sigma choices) ≤ #(layerWords (r+d) d) := by
    apply card_le_card_of_injOn insertWord
    · rintro ⟨C,π,ε⟩ hx
      obtain ⟨hc,hx⟩ := mem_sigma.mp hx
      exact C.mem_layerWords ε (h _ hc).1 (h _ hc).2 (choice_good hx)
    · rintro ⟨C,π,ε⟩ hx ⟨D,σ,δ⟩ hy he
      obtain ⟨hc,hx⟩ := mem_sigma.mp hx
      obtain ⟨hd,hy⟩ := mem_sigma.mp hy
      have hg : C.Good π := choice_good (x := (π,ε)) hx
      have hg' : D.Good σ := choice_good (x := (σ,δ)) hy
      change C.word π ε = D.word σ δ at he
      obtain ⟨rfl,rfl,rfl⟩ := C.recover π ε (D := D) (σ := σ) (δ := δ)
        (h C hc).2 hg (h D hd).2 hg' he
      rfl
  calc
    _ = ∑ _C ∈ S, 2^d * d.factorial := by simp
    _ ≤ ∑ C ∈ S, #(choices C) * d^25 := sum_le_sum fun C _ => choices_bound C hd
    _ = #(S.sigma choices) * d^25 := by rw [card_sigma, sum_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ inject

/-- The record consists entirely of finite permutation data. -/
instance finiteConfig : Finite (Config d s n) :=
  Finite.of_injective (fun C : Config d s n => (C.P.slot, C.H.slot, C.residual)) (by
    rintro ⟨⟨p,_,_,_⟩,⟨h,_,_,_⟩,w⟩ ⟨⟨p',_,_,_⟩,⟨h',_,_,_⟩,w'⟩ eq
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    rfl)

/-- A lower bound on the number of admissible pairs of layouts for each
old word yields the full finite insertion inequality. -/
theorem insert_count {a N : ℕ} (hd : 12 ≤ d)
    (cfg : ∀ w ∈ layerWords r a,
      N ≤ Nat.card {C : Config d (2*r) (2*(r+d)) // C.residual = w ∧ C.Blocked}) :
    count r a * 2^d * d.factorial * N ≤ count (r+d) d * d^25 := by
  classical
  let := Fintype.ofFinite (Config d (2*r) (2*(r+d)))
  let B := fun w => univ.filter fun C : Config d (2*r) (2*(r+d)) => C.residual = w ∧ C.Blocked
  have hB : (↑(layerWords r a) : Set _).PairwiseDisjoint B := by
    intro w _ v _ hne
    refine disjoint_left.mpr fun C hw hv => ?_
    exact hne ((mem_filter.mp hw).2.1.symm.trans (mem_filter.mp hv).2.1)
  let S := (layerWords r a).biUnion B
  have hs : count r a * N ≤ #S := by
    calc
      _ = ∑ _w ∈ layerWords r a, N := by simp [count]
      _ ≤ ∑ w ∈ layerWords r a, #(B w) := by
        refine sum_le_sum fun w hw => ?_
        have h := cfg w hw
        rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
      _ = #S := (card_biUnion hB).symm
  rw [show count r a * 2^d * d.factorial * N = count r a * N * (2^d * d.factorial) by ring]
  refine (Nat.mul_le_mul_right _ hs).trans (count_configs S hd ?_)
  intro C hc
  obtain ⟨w,hw,hc⟩ := mem_biUnion.mp hc
  obtain ⟨e,hb⟩ := (mem_filter.mp hc).2
  exact ⟨e.symm ▸ (mem_layerWords.mp hw).1, hb⟩

/-- Every word in this family has a legal time assignment. -/
theorem count_le_timed (r a : ℕ) :
    count r a ≤ Nat.card {w : Equiv.Perm (Fin (2*r)) // Timed w} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply card_le_card
  exact fun _ hw => mem_filter.mpr ⟨mem_univ _, (mem_layerWords.mp hw).1⟩

/-- The empty permutation supplies the initial word. -/
theorem count_zero_pos : 0 < count 0 0 := by
  let w : Equiv.Perm (Fin (2*0)) := Equiv.refl _
  let e : Fin 0 × Bool ≃ Fin 0 := Equiv.equivEmpty _ |>.trans (Equiv.equivEmpty _).symm
  have ht : Timed w := ⟨e, fun x => Fin.elim0 x.1, fun x => Fin.elim0 x.1⟩
  have hs : DisjointStarts w 0 := by
    refine ⟨Fin.elim0, fun {x} => Fin.elim0 x, ?_, fun i => Fin.elim0 i⟩
    ext i
    exact Fin.elim0 i
  exact card_pos.mpr ⟨w, mem_layerWords.mpr ⟨ht, hs, hs⟩⟩

end PetalInsert
