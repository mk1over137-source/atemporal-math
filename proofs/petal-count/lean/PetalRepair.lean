/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this formalization.
-/
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open Finset

/-!
# Conflict repair for the lower bound in Theorem 26

Model the two object orders by symmetric neighbour lists of degree at most
two. A permutation assigns the movable blocks to height slots. Singleton
labels remain fixed. Count offending blocks, charging a block-block conflict
at both endpoints. Averaging over a transposition with one fixed endpoint
gives the required expectation bound even with this double counting.
-/

namespace PetalRepair

/-- The left summand labels the movable blocks, the right the fixed singletons. -/
abbrev Obj (d s : ℕ) := Fin d ⊕ Fin s

/-- The neighbour data needed from one linear order. -/
structure Frame (d s : ℕ) where
  /-- The objects directly next to a given object in this order. -/
  nb : Obj d s → Finset (Obj d s)
  loopless : ∀ x, x ∉ nb x
  symm : ∀ {x y}, x ∈ nb y → y ∈ nb x
  degree : ∀ x, #(nb x) ≤ 2

variable {d s : ℕ} (P H : Frame d s)

/-- Assign height slots to the blocks and leave the singletons fixed. -/
def assign (π : Equiv.Perm (Fin d)) : Equiv.Perm (Obj d s) :=
  Equiv.sumCongr π (Equiv.refl _)

/-- A movable block is bad when at least one position neighbour is also
a height neighbour. -/
def bad (π : Equiv.Perm (Fin d)) : Finset (Fin d) :=
  univ.filter fun i =>
    ∃ y ∈ P.nb (.inl i), assign π y ∈ H.nb (assign π (.inl i))

private lemma mem_bad {π : Equiv.Perm (Fin d)} {i : Fin d} :
    i ∈ bad P H π ↔ ∃ y ∈ P.nb (.inl i), assign π y ∈ H.nb (assign π (.inl i)) := by
  simp [bad]

private lemma assign_other (π : Equiv.Perm (Fin d)) {i k : Fin d} {y : Obj d s}
    (hi : y ≠ .inl i) (hk : y ≠ .inl k) :
    assign (π * Equiv.swap i k) y = assign π y := by
  cases y with
  | inl j =>
    change Sum.inl (π (Equiv.swap i k j)) = Sum.inl (π j)
    rw [Equiv.swap_apply_of_ne_of_ne (fun h => hi (congrArg Sum.inl h))
      (fun h => hk (congrArg Sum.inl h))]
  | inr => rfl

private lemma assign_first (π : Equiv.Perm (Fin d)) (i k : Fin d) :
    assign (π * Equiv.swap i k) (.inl i : Obj d s) = assign π (.inl k) := by
  change Sum.inl (π (Equiv.swap i k i)) = Sum.inl (π k)
  rw [Equiv.swap_apply_left]

/-- Partners whose image would introduce a conflict at the first block. -/
private def forward (π : Equiv.Perm (Fin d)) (i : Fin d) : Finset (Obj d s) :=
  (P.nb (.inl i)).biUnion fun y => (H.nb (assign π y)).image (assign π).symm

private lemma card_forward (π : Equiv.Perm (Fin d)) (i : Fin d) :
    #(forward P H π i) ≤ 4 := by
  exact (card_biUnion_le_card_mul _ _ 2 (fun y _ =>
    card_image_le.trans (H.degree (assign π y)))).trans (Nat.mul_le_mul_right 2 (P.degree _))

/-- Partners whose position neighbours would be next to the old image. -/
private def backward (π : Equiv.Perm (Fin d)) (i : Fin d) : Finset (Obj d s) :=
  (H.nb (assign π (.inl i))).biUnion fun y => P.nb ((assign π).symm y)

private lemma card_backward (π : Equiv.Perm (Fin d)) (i : Fin d) :
    #(backward P H π i) ≤ 4 := by
  exact (card_biUnion_le_card_mul _ _ 2 (fun _ _ => P.degree _)).trans
    (Nat.mul_le_mul_right 2 (H.degree _))

private lemma first_bad {π : Equiv.Perm (Fin d)} {i k : Fin d}
    (h : i ∈ bad P H (π * Equiv.swap i k)) :
    Sum.inl k ∈ P.nb (.inl i) ∪ forward P H π i := by
  by_cases hk : Sum.inl k ∈ P.nb (.inl i)
  · exact mem_union_left _ hk
  obtain ⟨y, hy, h'⟩ := (mem_bad P H).mp h
  have hi : y ≠ .inl i := fun e => P.loopless _ (e ▸ hy)
  have hne : y ≠ .inl k := fun e => hk (e ▸ hy)
  rw [assign_first, assign_other π hi hne] at h'
  exact mem_union_right _ (mem_biUnion.mpr
    ⟨y, hy, mem_image.mpr ⟨assign π (.inl k), H.symm h', (assign π).symm_apply_apply _⟩⟩)

private lemma last_bad {π : Equiv.Perm (Fin d)} {i k : Fin d}
    (hk : Sum.inl k ∉ P.nb (.inl i)) (h : k ∈ bad P H (π * Equiv.swap i k)) :
    Sum.inl k ∈ backward P H π i := by
  obtain ⟨y, hy, h'⟩ := (mem_bad P H).mp h
  have hi : y ≠ .inl i := fun e => hk (P.symm (e ▸ hy))
  have hne : y ≠ .inl k := fun e => P.loopless _ (e ▸ hy)
  rw [assign_other π hi hne, Equiv.swap_comm i k, assign_first] at h'
  exact mem_biUnion.mpr ⟨assign π y, h', by simpa using P.symm hy⟩

private lemma blocked_le (U : Finset (Obj d s)) :
    #{k : Fin d | Sum.inl k ∈ U} ≤ #U := by
  exact card_le_card_of_injOn Sum.inl (fun _ hk => (mem_filter.mp hk).2)
    (fun _ _ _ _ h => Sum.inl.inj h)

private lemma card_forbidden (π : Equiv.Perm (Fin d)) (i : Fin d) :
    #(P.nb (.inl i) ∪ forward P H π i) ≤ 6 :=
  (card_union_le _ _).trans (Nat.add_le_add (P.degree _) (card_forward P H π i))

private lemma partner (hd : 12 ≤ d) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    ∃ k : Fin d, k ≠ i ∧ i ∉ bad P H (π * Equiv.swap i k) ∧
      k ∉ bad P H (π * Equiv.swap i k) := by
  let U := insert (.inl i) ((P.nb (.inl i) ∪ forward P H π i) ∪ backward P H π i)
  have hc : #U ≤ 11 := (card_insert_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add (card_forbidden P H π i) (card_backward P H π i))) 1)
  have hlt : #{k : Fin d | Sum.inl k ∈ U} < #(univ : Finset (Fin d)) := by
    rw [card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt ((blocked_le U).trans hc) (by omega)
  obtain ⟨k, hk, hnk⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hku : (Sum.inl k : Obj d s) ∉ U := fun h => hnk (mem_filter.mpr ⟨hk, h⟩)
  simp only [U, mem_insert, Sum.inl.injEq, mem_union, not_or] at hku
  refine ⟨k, hku.1, ?_, ?_⟩
  · intro h
    exact (mem_union.mp (first_bad P H h)).elim hku.2.1.1 hku.2.1.2
  · exact fun h => hku.2.2 (last_bad P H hku.2.1.1 h)

private lemma bad_subset (π : Equiv.Perm (Fin d)) (i k : Fin d)
    (hi : i ∉ bad P H (π * Equiv.swap i k)) (hk : k ∉ bad P H (π * Equiv.swap i k)) :
    bad P H (π * Equiv.swap i k) ⊆ bad P H π := by
  intro j hj
  have hji : (Sum.inl j : Obj d s) ≠ .inl i := fun h => hi (Sum.inl.inj h ▸ hj)
  have hjk : (Sum.inl j : Obj d s) ≠ .inl k := fun h => hk (Sum.inl.inj h ▸ hj)
  obtain ⟨y, hy, h⟩ := (mem_bad P H).mp hj
  have yi : y ≠ .inl i := by
    intro he
    subst y
    exact hi ((mem_bad P H).mpr ⟨.inl j, P.symm hy, H.symm h⟩)
  have yk : y ≠ .inl k := by
    intro he
    subst y
    exact hk ((mem_bad P H).mpr ⟨.inl j, P.symm hy, H.symm h⟩)
  rw [assign_other π yi yk, assign_other π hji hjk] at h
  exact (mem_bad P H).mpr ⟨y, hy, h⟩

/-- Every nonempty set of offending rows can be strictly reduced by one swap. -/
theorem repair_step (hd : 12 ≤ d) (π : Equiv.Perm (Fin d))
    (h : (bad P H π).Nonempty) :
    ∃ i k : Fin d, i ≠ k ∧ #(bad P H (π * Equiv.swap i k)) < #(bad P H π) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨k, hne, h₁, h₂⟩ := partner P H hd π i
  exact ⟨i, k, hne.symm, card_lt_card ⟨bad_subset P H π i k h₁ h₂, fun sub => h₁ (sub hi)⟩⟩

private lemma bad_probes (π : Equiv.Perm (Fin d)) (i : Fin d) :
    ∑ k : Fin d, (if i ∈ bad P H (π * Equiv.swap i k) then 1 else 0) ≤ 6 := by
  rw [← card_filter]
  refine (card_le_card ?_).trans ((blocked_le _).trans (card_forbidden P H π i))
  exact fun k hk => mem_filter.mpr ⟨mem_univ _, first_bad P H (mem_filter.mp hk).2⟩

private lemma bad_at (i : Fin d) :
    d * ∑ π : Equiv.Perm (Fin d), (if i ∈ bad P H π then 1 else 0) ≤
      d.factorial * 6 := by
  let f (π : Equiv.Perm (Fin d)) := if i ∈ bad P H π then 1 else 0
  calc
    d * ∑ π, f π = ∑ _k : Fin d, ∑ π, f π := by simp
    _ = ∑ k : Fin d, ∑ π, f (π * Equiv.swap i k) := by
      refine sum_congr rfl fun k _ => ?_
      exact (Equiv.sum_comp (Equiv.mulRight (Equiv.swap i k)) f).symm
    _ = ∑ π, ∑ k : Fin d, f (π * Equiv.swap i k) := sum_comm
    _ ≤ ∑ _π : Equiv.Perm (Fin d), 6 := sum_le_sum fun π _ => bad_probes P H π i
    _ = d.factorial * 6 := by simp [Fintype.card_perm]

/-- At most six bad rows on average over all assignments. -/
theorem total_bad :
    ∑ π : Equiv.Perm (Fin d), #(bad P H π) ≤ d.factorial * 6 := by
  by_cases h : d = 0
  · subst d
    simp [bad]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero h)
  calc
    d * ∑ π, #(bad P H π) =
        d * ∑ π, ∑ i : Fin d, (if i ∈ bad P H π then 1 else 0) := by simp
    _ = ∑ i : Fin d, d * ∑ π, (if i ∈ bad P H π then 1 else 0) := by
      rw [sum_comm, mul_sum]
    _ ≤ ∑ _i : Fin d, d.factorial * 6 := sum_le_sum fun i _ => bad_at P H i
    _ = d * (d.factorial * 6) := by simp

/-- Assignments with at most k offending rows. -/
def few (k : ℕ) : Finset (Equiv.Perm (Fin d)) :=
  univ.filter fun π => #(bad P H π) ≤ k

private lemma half_few : d.factorial ≤ 2 * #(few P H 12) := by
  let many := univ.filter fun π => ¬ #(bad P H π) ≤ 12
  have htotal : #(few P H 12) + #many = d.factorial := by
    simpa [few, many, Fintype.card_perm] using
      (card_filter_add_card_filter_not (s := univ) (fun π => #(bad P H π) ≤ 12))
  have hmany : #many * 12 ≤ d.factorial * 6 := by
    calc
      _ = ∑ _π ∈ many, 12 := by simp
      _ ≤ ∑ π ∈ many, #(bad P H π) :=
        sum_le_sum fun _ h => le_of_lt (lt_of_not_ge (mem_filter.mp h).2)
      _ ≤ ∑ π, #(bad P H π) := sum_le_sum_of_subset (subset_univ _)
      _ ≤ _ := total_bad P H
  omega

private lemma undo_swap (π : Equiv.Perm (Fin d)) (i k : Fin d) :
    π * Equiv.swap i k * Equiv.swap i k = π := by
  ext j
  simp

private lemma few_succ (hd : 12 ≤ d) (t : ℕ) :
    #(few P H (t + 1)) ≤ #(few P H t) * (d * d) := by
  let pairs : Finset (Fin d × Fin d) := univ
  let undo (x : Equiv.Perm (Fin d) × (Fin d × Fin d)) :=
    x.1 * Equiv.swap x.2.1 x.2.2
  have h : few P H (t + 1) ⊆ ((few P H t) ×ˢ pairs).image undo := by
    intro π hπ
    have hc : #(bad P H π) ≤ t + 1 := (mem_filter.mp hπ).2
    by_cases ht : #(bad P H π) ≤ t
    · let i : Fin d := ⟨0, by omega⟩
      exact mem_image.mpr ⟨(π, i, i),
        mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ht⟩, mem_univ _⟩,
        by ext; simp [undo]⟩
    obtain ⟨i, k, -, hk⟩ := repair_step P H hd π (card_pos.mp (by omega))
    refine mem_image.mpr ⟨(π * Equiv.swap i k, i, k),
      mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_univ _⟩, undo_swap π i k⟩
    exact Nat.le_of_lt_succ (lt_of_lt_of_le hk hc)
  refine (card_le_card h).trans (card_image_le.trans ?_)
  simp [pairs, Fintype.card_prod]

/-- The number of possible length-t swap records bounds the loss in the repair.
Equal endpoints allow identity swaps for padding. -/
theorem few_le (hd : 12 ≤ d) (t : ℕ) :
    #(few P H t) ≤ #(few P H 0) * (d * d)^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ← mul_assoc]
    exact (few_succ P H hd t).trans (Nat.mul_le_mul_right _ ih)

/-- At least d!/(2 d²⁴) permutations have no conflicting adjacency
involving a movable block. -/
theorem many_good (hd : 12 ≤ d) :
    d.factorial ≤ 2 * d^24 * #{π : Equiv.Perm (Fin d) | bad P H π = ∅} := by
  have h₀ : few P H 0 = (univ.filter fun π => bad P H π = ∅) := by
    ext π
    simp [few]
  calc
    _ ≤ 2 * #(few P H 12) := half_few P H
    _ ≤ 2 * (#(few P H 0) * (d * d)^12) :=
      Nat.mul_le_mul_left _ (few_le P H hd 12)
    _ = _ := by rw [h₀]; ring

/-- A family of disjoint nonempty intervals in one of the two orders.
A block has length two and a singleton has length one in the application. -/
structure Placement (d s : ℕ) where
  /-- Rank of the first endpoint. -/
  lo : Obj d s → ℕ
  /-- Rank of the last endpoint. -/
  hi : Obj d s → ℕ
  valid : ∀ x, lo x ≤ hi x
  sep : ∀ {x y}, x ≠ y → hi x < lo y ∨ hi y < lo x

namespace Placement

variable (L : Placement d s)

/-- Each interval can have at most one left and one right neighbour. -/
def frame : Frame d s where
  nb x := univ.filter fun y => L.hi y + 1 = L.lo x ∨ L.hi x + 1 = L.lo y
  loopless x := by
    have h := L.valid x
    simp only [mem_filter, mem_univ, true_and, or_self]
    omega
  symm := by
    intro x y h
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.symm⟩
  degree x := by
    rw [filter_or]
    refine (card_union_le _ _).trans (Nat.add_le_add (card_le_one.mpr ?_) (card_le_one.mpr ?_))
    · intro a ha b hb
      by_contra h
      have := L.sep h
      have := L.valid a
      have := L.valid b
      have := (mem_filter.mp ha).2
      have := (mem_filter.mp hb).2
      omega
    · intro a ha b hb
      by_contra h
      have := L.sep h
      have := L.valid a
      have := L.valid b
      have := (mem_filter.mp ha).2
      have := (mem_filter.mp hb).2
      omega

/-- Inclusive interval membership. -/
def holds (x : Obj d s) (n : ℕ) : Prop := L.lo x ≤ n ∧ n ≤ L.hi x

/-- Two entries from different objects can be consecutive only if the
objects are neighbours. -/
theorem neighbour {x y : Obj d s} (hne : x ≠ y) {a b : ℕ}
    (ha : L.holds x a) (hb : L.holds y b) (hc : a + 1 = b ∨ b + 1 = a) :
    y ∈ L.frame.nb x := by
  have h := L.sep hne
  unfold holds at ha hb
  exact mem_filter.mpr ⟨mem_univ _, by omega⟩

end Placement

/-- No orientation of two different objects, at least one a movable block,
can give an unintended deletion when their assignment has no bad block.
The endpoints range independently over their full intervals. -/
theorem no_extra (L R : Placement d s) {π : Equiv.Perm (Fin d)}
    (h : bad L.frame R.frame π = ∅) {i : Fin d} {y : Obj d s} (hne : .inl i ≠ y)
    {a b c e : ℕ} (ha : L.holds (.inl i) a) (hb : L.holds y b)
    (hc : R.holds (assign π (.inl i)) c) (he : R.holds (assign π y) e)
    (hab : a + 1 = b ∨ b + 1 = a) (hce : c + 1 = e ∨ e + 1 = c) : False := by
  have hi := (mem_bad L.frame R.frame (π := π) (i := i)).mpr
    ⟨y, L.neighbour hne ha hb hab,
      R.neighbour (fun hxy => hne ((assign π).injective hxy)) hc he hce⟩
  exact (notMem_empty _ (h ▸ hi))

end PetalRepair
