/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed the Lean proof.
-/
import PetalInsert
import Mathlib.Order.Interval.Finset.Fin

/-!
# From gap occupancies to layouts

A weak composition g places g j pairs immediately before old entry j,
and the final part counts pairs beyond all the old entries. The rank
of an old entry counts all preceding old entries and twice the number
of preceding pairs. Counting how many old entries precede a pair gives
the rank of its first endpoint by the same rule.
-/

namespace PetalInsert

open Finset

variable {d s n : ℕ}

namespace Gaps

variable (g : Fin (s+1) → ℕ)

/-- Number of inserted pairs in the first t gaps. -/
private def before (t : ℕ) : ℕ :=
  ∑ j : Fin (s+1) with j.val < t, g j

private lemma before_mono : Monotone (before g) := by
  intro i j h
  apply sum_le_sum_of_subset
  intro k hk
  exact mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hk).2 h⟩

private lemma before_le (t : ℕ) : before g t ≤ ∑ j, g j :=
  sum_le_sum_of_subset (filter_subset _ _)

private lemma before_all : before g (s+1) = ∑ j, g j := by
  unfold before
  rw [filter_true_of_mem (fun i _ => i.isLt)]

private lemma before_succ (j : Fin (s+1)) :
    before g (j.val+1) = g j + before g j.val := by
  have h : univ.filter (fun i : Fin (s+1) => i.val < j.val+1) =
      insert j (univ.filter (fun i => i.val < j.val)) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    omega
  unfold before
  rw [h, sum_insert (by simp)]

/-- Old entry j precedes block i exactly when the first j+1 gaps
contain at most i blocks, numbering from zero. -/
private def preceding (i : ℕ) : Finset (Fin s) :=
  univ.filter fun j => before g (j.val+1) ≤ i

private lemma preceding_mono {i k : ℕ} (h : i ≤ k) :
    #(preceding g i) ≤ #(preceding g k) :=
  card_le_card fun _ hk => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2.trans h⟩

private lemma preceding_le {i : ℕ} {j : Fin s} (h : i < before g (j.val+1)) :
    #(preceding g i) ≤ j.val := by
  rw [← Fin.card_Iio j]
  apply card_le_card
  intro k hk
  rw [mem_Iio]
  by_contra! h'
  exact h.not_ge ((before_mono g (Nat.succ_le_succ h')).trans (mem_filter.mp hk).2)

private lemma preceding_gt {i : ℕ} {j : Fin s} (h : before g (j.val+1) ≤ i) :
    j.val + 1 ≤ #(preceding g i) := by
  rw [← Fin.card_Iic j]
  apply card_le_card
  intro k hk
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  exact (before_mono g (Nat.succ_le_succ (show k ≤ j from mem_Iic.mp hk))).trans h

private def rank : Entry d s → ℕ
  | .inl (i,b) => 2*i.val + #(preceding g i.val) + b.toNat
  | .inr j => j.val + 2*before g (j.val+1)

private lemma rank_lt (hn : n = 2*d+s) (hg : ∑ j, g j = d) (x : Entry d s) :
    rank g x < n := by
  rcases x with ⟨i,b⟩ | j
  · have h : #(preceding g i.val) ≤ s := by simpa using card_le_univ (preceding g i.val)
    simp only [rank]
    cases b <;> simp only [Bool.toNat_true, Bool.toNat_false] <;> omega
  · have h := before_le g (j.val+1)
    simp only [rank]
    omega

private lemma old_lt {j k : Fin s} (h : j < k) :
    rank g (d := d) (.inr j) < rank g (d := d) (.inr k) := by
  have : before g (j.val+1) ≤ before g (k.val+1) := before_mono g (by omega)
  simp only [rank]
  omega

private lemma block_lt {i k : Fin d} (h : i < k) (b c : Bool) :
    rank g (.inl (i,b)) < rank g (.inl (k,c)) := by
  have : #(preceding g i.val) ≤ #(preceding g k.val) := preceding_mono g (by omega)
  simp only [rank]
  cases b <;> simp only [Bool.toNat_true, Bool.toNat_false] <;> omega

private lemma separate (i : Fin d) (b : Bool) (j : Fin s) :
    rank g (.inl (i,b)) ≠ rank g (d := d) (.inr j) := by
  simp only [rank]
  rcases lt_or_ge i.val (before g (j.val+1)) with h | h
  · have := preceding_le g (j := j) h
    cases b <;> simp only [Bool.toNat_true, Bool.toNat_false] <;> omega
  · have := preceding_gt g (j := j) h
    omega

private lemma rank_injective : Function.Injective (rank g (d := d)) := by
  rintro (⟨i,b⟩ | j) (⟨k,c⟩ | l) h
  · rcases lt_trichotomy i k with hi | rfl | hk
    · exact ((block_lt g hi b c).ne h).elim
    · cases b <;> cases c <;> simp_all [rank]
    · exact ((block_lt g hk c b).ne h.symm).elim
  · exact (separate g i b l h).elim
  · exact (separate g k c j h.symm).elim
  · exact congrArg Sum.inr ((show StrictMono (fun j => rank g (d := d) (.inr j))
      from fun _ _ h' => old_lt g h').injective h)

end Gaps

open Gaps

/-- Construct a layout from any weak composition of d into s+1 parts. -/
noncomputable def layoutOfGaps (hn : n = 2*d + s)
    (g : Fin (s+1) → ℕ) (hg : ∑ i, g i = d) : Layout d s n where
  slot := Equiv.ofBijective (fun x => ⟨rank g x, rank_lt g hn hg x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => rank_injective g (congrArg Fin.val h), by
        simp [Entry, Fintype.card_sum, Fintype.card_prod, hn, Nat.mul_comm]⟩)
  next i := rfl
  blocks := fun _ _ h => block_lt g h false false
  old := fun _ _ h => old_lt (d:=d) g h

private lemma before_eq (hn : n = 2*d + s) {g g' : Fin (s+1) → ℕ}
    (hg : ∑ i, g i = d) (hg' : ∑ i, g' i = d)
    (h : layoutOfGaps hn g hg = layoutOfGaps hn g' hg') {t : ℕ} (ht : t ≤ s+1) :
    before g t = before g' t := by
  by_cases he : t = s+1
  · rw [he, before_all, before_all, hg, hg']
  cases t with
  | zero => simp [before]
  | succ t =>
    let j : Fin s := ⟨t, by omega⟩
    have e := congrArg (fun L => (L.slot (.inr j)).val) h
    change t + 2*before g (t+1) = t + 2*before g' (t+1) at e
    omega

/-- Different gap occupancies produce different layouts. -/
theorem layoutOfGaps_inj (hn : n = 2*d + s) {g g' : Fin (s+1) → ℕ}
    (hg : ∑ i, g i = d) (hg' : ∑ i, g' i = d)
    (h : layoutOfGaps hn g hg = layoutOfGaps hn g' hg') : g = g' := by
  funext j
  have e := before_eq hn hg hg' h (Nat.succ_le_of_lt j.isLt)
  rw [before_succ, before_succ, before_eq hn hg hg' h j.isLt.le] at e
  exact Nat.add_right_cancel e

/-- A positive occupancy in the interior gap blocks a previously adjacent pair. -/
theorem layoutOfGaps_skip (hn : n = 2*d + s) (g : Fin (s+1) → ℕ)
    (hg : ∑ i, g i = d) {i j : Fin s} (hij : i.val + 1 = j.val)
    (h : 0 < g (Fin.castSucc j)) :
    ¬ Adj ((layoutOfGaps hn g hg).slot (.inr i)) ((layoutOfGaps hn g hg).slot (.inr j)) := by
  let a := i.val + 2*before g (i.val+1)
  let b := j.val + 2*before g (j.val+1)
  change ¬ (a + 1 = b ∨ b + 1 = a)
  have hb := before_succ g (Fin.castSucc j)
  rw [Fin.val_castSucc] at hb
  dsimp [a,b]
  rw [hij, hb]
  omega

end PetalInsert
