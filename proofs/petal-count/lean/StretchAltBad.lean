/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this part of the Lean proof for the petal count manuscript.
-/
import PetalLayout
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# The mean number of blocks with a neighbour in both orders

For fixed gap occupancies and a uniform assignment of the blocks to the height blocks.
-/

namespace StretchAlt

open Finset PetalRepair PetalInsert

variable {d s n : ℕ}

/-- Blocks next to a given object. -/
def blk (P : Frame d s) (x : Obj d s) : Finset (Fin d) := univ.filter fun i => .inl i ∈ P.nb x

private theorem sum_value (f : Fin d → ℕ) (i : Fin d) :
    d * ∑ π : Equiv.Perm (Fin d), f (π i) = d.factorial * ∑ h, f h := by
  have h (j : Fin d) : ∑ π : Equiv.Perm (Fin d), f (π i) = ∑ π : Equiv.Perm (Fin d), f (π j) := by
    rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) (fun π => f (π i))]
    simp
  calc
    _ = ∑ _j : Fin d, ∑ π : Equiv.Perm (Fin d), f (π i) := by simp
    _ = ∑ π : Equiv.Perm (Fin d), ∑ j, f (π j) := by rw [sum_congr rfl fun j _ => h j, sum_comm]
    _ = ∑ _π : Equiv.Perm (Fin d), ∑ h, f h := sum_congr rfl fun π _ => Equiv.sum_comp π f
    _ = _ := by simp [Fintype.card_perm]

private theorem sum_two (R : Fin d → Fin d → Prop) [∀ a b, Decidable (R a b)]
    (hR : ∀ a, #{b | R a b} ≤ 2) {i j : Fin d} (hij : j ≠ i) :
    (d-1) * ∑ π : Equiv.Perm (Fin d), (if R (π i) (π j) then 1 else 0) ≤ 2 * d.factorial := by
  have h : ∀ k ∈ univ.erase i, ∑ π : Equiv.Perm (Fin d), (if R (π i) (π j) then 1 else 0) =
      ∑ π : Equiv.Perm (Fin d), (if R (π i) (π k) then 1 else 0) := by
    intro k hk
    have hk' := (mem_erase.mp hk).1
    rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap j k))
      (fun π => if R (π i) (π j) then 1 else 0)]
    simp [Equiv.swap_apply_of_ne_of_ne hij.symm hk'.symm]
  calc
    _ = ∑ _k ∈ univ.erase i, ∑ π : Equiv.Perm (Fin d), (if R (π i) (π j) then 1 else 0) := by
      simp [card_erase_of_mem]
    _ = ∑ π : Equiv.Perm (Fin d), ∑ k ∈ univ.erase i, (if R (π i) (π k) then 1 else 0) := by
      rw [sum_congr rfl h, sum_comm]
    _ ≤ ∑ _π : Equiv.Perm (Fin d), 2 := by
      refine sum_le_sum fun π _ => ?_
      refine (sum_le_sum_of_subset (subset_univ _)).trans ?_
      rw [Equiv.sum_comp π (fun k => if R (π i) k then 1 else 0), ← card_filter]
      exact hR _
    _ = _ := by simp [Fintype.card_perm, mul_comm]

/-- Sum over all assignments of the number of blocks that keep a neighbour. The first sum
counts the pairs of blocks that touch the same old entry in the two orders. The second one counts
ordered pairs of blocks that are neighbours in position. -/
theorem bad_mean (P H : Frame d s) :
    (d-1) * (d * ∑ π : Equiv.Perm (Fin d), #(bad P H π)) ≤
      (d-1) * (d.factorial * ∑ y : Fin s, #(blk P (.inr y)) * #(blk H (.inr y))) +
        d * (2 * d.factorial * ∑ i : Fin d, #(blk P (.inl i))) := by
  let u (i : Fin d) (y : Fin s) : ℕ := if (.inl i : Obj d s) ∈ P.nb (.inr y) then 1 else 0
  let v (h : Fin d) (y : Fin s) : ℕ := if (.inl h : Obj d s) ∈ H.nb (.inr y) then 1 else 0
  let c (i j : Fin d) : ℕ := if (.inl j : Obj d s) ∈ P.nb (.inl i) then 1 else 0
  let R (a b : Fin d) : Prop := (.inl b : Obj d s) ∈ H.nb (.inl a)
  have hR (a : Fin d) : #{b | R a b} ≤ 2 :=
    (card_le_card_of_injOn Sum.inl (fun _ hk => (mem_filter.mp hk).2)
      (fun _ _ _ _ h => Sum.inl.inj h)).trans (H.degree _)
  have point (π : Equiv.Perm (Fin d)) (i : Fin d) : (if i ∈ bad P H π then 1 else 0) ≤
      ∑ y, u i y * v (π i) y + ∑ j, c i j * (if R (π i) (π j) then 1 else 0) := by
    split
    swap
    · exact Nat.zero_le _
    next hi =>
      obtain ⟨y, hy, h⟩ := (mem_filter.mp hi).2
      cases y with
      | inr y =>
        have h₁ : u i y * v (π i) y = 1 := by
          have a := P.symm hy
          have b := H.symm h
          simp only [u, v]
          rw [ite_eq_left a, ite_eq_left (show (.inl (π i) : Obj d s) ∈ H.nb (.inr y) from b)]
        have := single_le_sum (f := fun y => u i y * v (π i) y) (fun _ _ => Nat.zero_le _)
          (mem_univ y)
        omega
      | inl j =>
        have h₁ : c i j * (if R (π i) (π j) then 1 else 0) = 1 := by
          simp only [c]
          rw [ite_eq_left hy, ite_eq_left (show R (π i) (π j) from h)]
        have := single_le_sum (f := fun j => c i j * (if R (π i) (π j) then 1 else 0))
          (fun _ _ => Nat.zero_le _) (mem_univ j)
        omega
  have old : d * ∑ π : Equiv.Perm (Fin d), ∑ i, ∑ y, u i y * v (π i) y =
      d.factorial * ∑ y : Fin s, #(blk P (.inr y)) * #(blk H (.inr y)) := by
    calc
      _ = ∑ y, ∑ i, u i y * (d * ∑ π : Equiv.Perm (Fin d), v (π i) y) := by
        rw [sum_comm, mul_sum]
        simp only [mul_sum]
        rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
        refine sum_congr rfl fun y _ => sum_congr rfl fun i _ => sum_congr rfl fun π _ => ?_
        ring
      _ = ∑ y, ∑ i, u i y * (d.factorial * ∑ h, v h y) := by
        refine sum_congr rfl fun y _ => sum_congr rfl fun i _ => ?_
        rw [sum_value (fun h => v h y) i]
      _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun y _ => ?_
        rw [← sum_mul, blk, blk, card_filter, card_filter]
        ring
  have new : (d-1) * ∑ π : Equiv.Perm (Fin d), ∑ i, ∑ j,
      c i j * (if R (π i) (π j) then 1 else 0) ≤
      2 * d.factorial * ∑ i : Fin d, #(blk P (.inl i)) := by
    calc
      _ = ∑ i, ∑ j, c i j *
          ((d-1) * ∑ π : Equiv.Perm (Fin d), (if R (π i) (π j) then 1 else 0)) := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [← mul_sum]
        ring
      _ ≤ ∑ i, ∑ j, c i j * (2 * d.factorial) := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        by_cases h : j = i
        · subst j
          simp [c, P.loopless]
        · exact Nat.mul_le_mul_left _ (sum_two R hR h)
      _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_mul, blk, card_filter]
        ring
  calc
    _ = (d-1) * (d * ∑ π : Equiv.Perm (Fin d), ∑ i, (if i ∈ bad P H π then 1 else 0)) := by simp
    _ ≤ (d-1) * (d * ∑ π : Equiv.Perm (Fin d), ∑ i,
        (∑ y, u i y * v (π i) y + ∑ j, c i j * (if R (π i) (π j) then 1 else 0))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (sum_le_sum fun π _ => sum_le_sum fun i _ => point π i))
    _ = (d-1) * (d * ∑ π : Equiv.Perm (Fin d), ∑ i, ∑ y, u i y * v (π i) y) +
        d * ((d-1) * ∑ π : Equiv.Perm (Fin d), ∑ i, ∑ j,
          c i j * (if R (π i) (π j) then 1 else 0)) := by
      simp only [sum_add_distrib]
      ring
    _ ≤ _ := by
      rw [old]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ new) _

/-- A single block is bad only if it touches the same old entry in both orders. -/
theorem bad_single (P H : Frame 1 s) :
    ∑ π : Equiv.Perm (Fin 1), #(bad P H π) ≤
      ∑ y : Fin s, #(blk P (.inr y)) * #(blk H (.inr y)) := by
  rw [Fintype.sum_unique]
  by_cases h : bad P H default = ∅
  · rw [h, card_empty]
    exact Nat.zero_le _
  obtain ⟨i, hi⟩ := ne_empty_iff_nonempty.mp h
  obtain ⟨y, hy, hy'⟩ := (mem_filter.mp hi).2
  cases y with
  | inl j =>
    obtain rfl : j = i := Subsingleton.elim _ _
    exact (P.loopless _ hy).elim
  | inr y =>
    have h₁ : 0 < #(blk P (.inr y)) := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, P.symm hy⟩⟩
    have h₂ : 0 < #(blk H (.inr y)) :=
      card_pos.mpr ⟨_, mem_filter.mpr ⟨mem_univ _, H.symm hy'⟩⟩
    calc
      _ ≤ 1 := by simpa using card_le_univ (bad P H default)
      _ ≤ #(blk P (.inr y)) * #(blk H (.inr y)) := Nat.mul_pos h₁ h₂
      _ ≤ _ := single_le_sum (f := fun y => #(blk P (.inr y)) * #(blk H (.inr y)))
        (fun _ _ => Nat.zero_le _) (mem_univ y)

/-- The two gaps next to old rank j. -/
def side (j : Fin s) (b : Bool) : Fin (s+1) := if b then j.succ else j.castSucc

/-- Occupancy of the first t gaps. -/
private def pre (g : Fin (s+1) → ℕ) (t : ℕ) : ℕ := ∑ j : Fin (s+1) with j.val < t, g j

private theorem pre_mono (g : Fin (s+1) → ℕ) {i j : ℕ} (h : i ≤ j) : pre g i ≤ pre g j :=
  sum_le_sum_of_subset fun _ hk =>
    mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hk).2 h⟩

private theorem pre_all (g : Fin (s+1) → ℕ) : pre g (s+1) = ∑ j, g j := by
  unfold pre
  rw [filter_true_of_mem (fun i _ => i.isLt)]

private theorem pre_succ (g : Fin (s+1) → ℕ) (j : Fin (s+1)) :
    pre g (j.val+1) = g j + pre g j.val := by
  have h : univ.filter (fun i : Fin (s+1) => i.val < j.val+1) =
      insert j (univ.filter (fun i => i.val < j.val)) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    omega
  unfold pre
  rw [h, sum_insert (by simp)]

variable (hn : n = 2*d + s) (g : Fin (s+1) → ℕ) (hg : ∑ i, g i = d)

private theorem old_rank (j : Fin s) :
    ((layoutOfGaps hn g hg).slot (.inr j)).val = j.val + 2 * pre g (j.val+1) := rfl

/-- The gap before an old entry is occupied if a block ends there. -/
private theorem hit_left {i : Fin d} {j : Fin s}
    (h : ((layoutOfGaps hn g hg).slot (.inl (i,true))).val + 1 =
      ((layoutOfGaps hn g hg).slot (.inr j)).val) : 0 < g j.castSucc := by
  by_contra h₀
  have hp := pre_succ g j.castSucc
  rw [Fin.val_castSucc] at hp
  have hr := old_rank hn g hg j
  rcases Nat.eq_zero_or_pos j.val with hj | hj
  · have : pre g 0 = 0 := by simp [pre]
    rw [hj] at hp hr
    omega
  · have hr' := old_rank hn g hg ⟨j.val - 1, by omega⟩
    simp only [Nat.sub_add_cancel hj] at hr'
    have e : (layoutOfGaps hn g hg).slot (.inl (i,true)) =
        (layoutOfGaps hn g hg).slot (.inr ⟨j.val - 1, by omega⟩) := Fin.ext (by omega)
    cases (layoutOfGaps hn g hg).slot.injective e

private theorem hit_right {i : Fin d} {j : Fin s}
    (h : ((layoutOfGaps hn g hg).slot (.inr j)).val + 1 =
      ((layoutOfGaps hn g hg).slot (.inl (i,false))).val) : 0 < g j.succ := by
  by_contra h₀
  have hp := pre_succ g j.succ
  rw [Fin.val_succ] at hp
  have hr := old_rank hn g hg j
  by_cases hj : j.val + 1 < s
  · have hr' := old_rank hn g hg ⟨j.val + 1, hj⟩
    simp only at hr'
    have e : (layoutOfGaps hn g hg).slot (.inl (i,false)) =
        (layoutOfGaps hn g hg).slot (.inr ⟨j.val + 1, hj⟩) := Fin.ext (by omega)
    cases (layoutOfGaps hn g hg).slot.injective e
  · have ha : pre g (j.val + 1 + 1) = d := by
      rw [show j.val + 1 + 1 = s + 1 by omega, pre_all, hg]
    have := ((layoutOfGaps hn g hg).slot (.inl (i,false))).isLt
    omega

omit hn g hg in
theorem blk_old (hn : n = 2*d + s) (g : Fin (s+1) → ℕ) (hg : ∑ i, g i = d)
    (ρ : Equiv.Perm (Fin s)) (y : Fin s) :
    #(blk ((layoutOfGaps hn g hg).place ρ).frame (.inr y)) ≤ #{b | 0 < g (side (ρ y) b)} := by
  let L := layoutOfGaps hn g hg
  have mem (i : Fin d) (hi : i ∈ blk (L.place ρ).frame (.inr y)) :
      (L.slot (.inl (i,true))).val + 1 = (L.slot (.inr (ρ y))).val ∨
        (L.slot (.inr (ρ y))).val + 1 = (L.slot (.inl (i,false))).val :=
    (mem_filter.mp (mem_filter.mp hi).2).2
  refine card_le_card_of_injOn
    (fun i => decide ((L.slot (.inr (ρ y))).val + 1 = (L.slot (.inl (i,false))).val)) ?_ ?_
  · intro i hi
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_cases h : (L.slot (.inr (ρ y))).val + 1 = (L.slot (.inl (i,false))).val
    · simp only [h, decide_true, side, ite_true]
      exact hit_right hn g hg h
    · simp only [h, decide_false, side]
      exact hit_left hn g hg ((mem i hi).resolve_right h)
  · intro i hi j hj h
    dsimp only at h
    rw [decide_eq_decide] at h
    have hi' := mem i hi
    have hj' := mem j hj
    by_cases hc : (L.slot (.inr (ρ y))).val + 1 = (L.slot (.inl (i,false))).val
    · have e : L.slot (.inl (i,false)) = L.slot (.inl (j,false)) :=
        Fin.ext (hc.symm.trans (h.mp hc))
      simpa using L.slot.injective e
    · have h₁ := hi'.resolve_right hc
      have h₂ := hj'.resolve_right (fun e => hc (h.mpr e))
      have e : L.slot (.inl (i,true)) = L.slot (.inl (j,true)) := Fin.ext (by omega)
      simpa using L.slot.injective e

theorem blk_block (hn : n = 2*d + s) (g : Fin (s+1) → ℕ) (hg : ∑ i, g i = d)
    (ρ : Equiv.Perm (Fin s)) :
    ∑ i : Fin d, #(blk ((layoutOfGaps hn g hg).place ρ).frame (.inl i)) ≤
      2 * (d - #{x | 0 < g x}) := by
  let L := layoutOfGaps hn g hg
  let E (i j : Fin d) : Prop := (L.slot (.inl (i,true))).val + 1 = (L.slot (.inl (j,false))).val
  let F : Finset (Fin d) := univ.filter fun i => ∃ j, E i j
  have one (i : Fin d) : #{j | E i j} ≤ if i ∈ F then 1 else 0 := by
    split
    · refine card_le_one.mpr fun j hj k hk => ?_
      have h₁ : E i j := (mem_filter.mp hj).2
      have h₂ : E i k := (mem_filter.mp hk).2
      have e : L.slot (.inl (j,false)) = L.slot (.inl (k,false)) := Fin.ext (h₁.symm.trans h₂)
      simpa using L.slot.injective e
    next h =>
      refine (card_eq_zero.mpr (filter_eq_empty_iff.mpr fun j _ hj => ?_)).le
      exact h (mem_filter.mpr ⟨mem_univ _, j, hj⟩)
  have tot : ∑ i, #{j | E i j} ≤ #F := by
    refine (sum_le_sum fun i _ => one i).trans_eq ?_
    simp
  have flip : ∑ i, #{j | E j i} = ∑ i, #{j | E i j} := by
    simp only [card_filter]
    exact sum_comm
  have cover : ∑ i : Fin d, #(blk (L.place ρ).frame (.inl i)) ≤
      ∑ i, #{j | E j i} + ∑ i, #{j | E i j} := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => (card_le_card fun j hj => ?_).trans (card_union_le _ _)
    have h : E j i ∨ E i j := (mem_filter.mp (mem_filter.mp hj).2).2
    exact mem_union.mpr (h.imp (fun h => mem_filter.mpr ⟨mem_univ _, h⟩)
      (fun h => mem_filter.mpr ⟨mem_univ _, h⟩))
  -- the last block of an occupied gap is not followed by a block
  let top (x : Fin (s+1)) : ℕ := x.val + 2 * pre g (x.val+1)
  have top_old (j : Fin s) : top j.castSucc = (L.slot (.inr j)).val := rfl
  have top_last : top (Fin.last s) = n := by
    simp only [top, Fin.val_last]
    rw [pre_all, hg]
    omega
  have not_start (x : Fin (s+1)) (i : Fin d) (b : Bool) : (L.slot (.inl (i,b))).val ≠ top x := by
    intro h
    refine Fin.lastCases (fun h => ?_) (fun j h => ?_) x h
    · rw [top_last] at h
      have := (L.slot (.inl (i,b))).isLt
      omega
    · rw [top_old] at h
      cases L.slot.injective (Fin.ext h)
  have last (x : Fin (s+1)) (hx : 0 < g x) :
      ∃ i, (L.slot (.inl (i,true))).val + 1 = top x := by
    have hp := pre_succ g x
    have hle : top x ≤ n := by
      have := pre_mono g (show x.val + 1 ≤ s + 1 by omega)
      rw [pre_all, hg] at this
      simp only [top]
      omega
    have hpos : 2 ≤ top x := by simp only [top]; omega
    obtain ⟨z, hz⟩ := L.slot.surjective ⟨top x - 1, by omega⟩
    have hz' := congrArg Fin.val hz
    simp only at hz'
    rcases z with ⟨i, b⟩ | j
    · cases b
      · have := L.next i
        exact (not_start x i true (by omega)).elim
      · exact ⟨i, by omega⟩
    · have hr : (L.slot (.inr j)).val = j.val + 2 * pre g (j.val+1) := rfl
      simp only [top] at hz'
      rcases Nat.lt_or_ge j.val x.val with hj | hj
      · have := pre_mono g (show j.val + 1 ≤ x.val by omega)
        omega
      · have := pre_mono g (show x.val + 1 ≤ j.val + 1 by omega)
        omega
  have ends : #{x | 0 < g x} ≤ #Fᶜ := by
    refine card_le_card_of_forall_subsingleton
      (fun x i => (L.slot (.inl (i,true))).val + 1 = top x) (fun x hx => ?_) (fun i _ => ?_)
    · obtain ⟨i, hi⟩ := last x (mem_filter.mp hx).2
      refine ⟨i, mem_compl.mpr fun hF => ?_, hi⟩
      obtain ⟨j, hj⟩ := (mem_filter.mp hF).2
      exact not_start x j false (hj.symm.trans hi)
    · rintro x ⟨-, hx⟩ y ⟨-, hy⟩
      have e : top x = top y := hx.symm.trans hy
      simp only [top] at e
      rcases lt_trichotomy x.val y.val with h | h | h
      · have := pre_mono g (show x.val + 1 ≤ y.val + 1 by omega)
        omega
      · exact Fin.ext h
      · have := pre_mono g (show y.val + 1 ≤ x.val + 1 by omega)
        omega
  rw [card_compl, Fintype.card_fin] at ends
  have hF : #F ≤ d := by simpa using card_le_univ F
  change ∑ i : Fin d, #(blk (L.place ρ).frame (.inl i)) ≤ _
  omega

end StretchAlt
