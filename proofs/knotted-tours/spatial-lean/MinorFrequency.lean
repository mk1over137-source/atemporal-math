/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import MinorLists

/-! # The influence of changing two vertex labels -/

namespace ExchangeMinor

open Equiv Finset EightTrials
open scoped BigOperators

theorem uniform_value {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [Nonempty α] (f : α → β)
    (h : ∀ π : Perm β, ∃ e : Perm α, ∀ i, f (e i) = π (f i)) (a : β) :
    (𝔼 i, if f i = a then (1 : ℝ) else 0) = 1 / Fintype.card β := by
  let g (b : β) (i : α) : ℝ := if f i = b then 1 else 0
  have he (b : β) : (𝔼 i, g b i) = 𝔼 i, g a i := by
    obtain ⟨e,he⟩ := h (swap b a)
    refine Fintype.expect_equiv e _ _ ?_
    intro i
    have hh : swap b a (f i) = a ↔ f i = b := by
      rw [← (swap b a).injective.eq_iff (a := f i) (b := b),swap_apply_left]
    simp [g,he,hh]
  have hs : (∑ b, 𝔼 i, g b i) = 1 := by
    rw [← expect_sum_comm]
    simp [g]
  simp_rw [he] at hs
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm] at hs
  exact (eq_div_iff (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨a⟩) : (0:ℝ) < _).ne').mpr hs

theorem one_position {α : Type*} {N n : ℕ} [Fintype α] [Nonempty α]
    (f : α → Fin N) (h : ∀ π : Perm (Fin N), ∃ e : Perm α, ∀ i, f (e i) = π (f i))
    {p : Fin N → Fin n} (hp : Function.Injective p) (a : Fin n) :
    (𝔼 i, if p (f i) = a then (1 : ℝ) else 0) ≤ 1 / N := by
  by_cases ha : ∃ b, p b = a
  · obtain ⟨b,rfl⟩ := ha
    simp only [hp.eq_iff,uniform_value f h b,Fintype.card_fin]
    exact le_rfl
  push Not at ha
  simp [ha]

variable {N r n : ℕ}

private theorem row_equiv (i : Fin r) (j : Fin 3) (π : Perm (Fin (3*N))) :
    ∃ e : Perm (Sample N r), ∀ s, (e s).1 i j = π (s.1 i j) :=
  ⟨prodCongr (arrowCongr (Equiv.refl _) (embeddingCongr (Equiv.refl _) π)) (Equiv.refl _),fun _ => rfl⟩

private theorem column_equiv (i : Fin r) (π : Perm (Fin N)) :
    ∃ e : Perm (Sample N r), ∀ s, (e s).2 i = π (s.2 i) :=
  ⟨prodCongr (Equiv.refl _) (arrowCongr (Equiv.refl _) π),fun _ => rfl⟩

/-- Indicator that slot z of the sampled minor reads position a. -/
def touch (n : ℕ) (a : Fin n) (z : Index r) (s : Sample (n/16) r) : ℝ :=
  if position n s z = a then 1 else 0

theorem touch_mean (h : 2*r ≤ n/16) (a : Fin n) (z : Index r) :
    (𝔼 s, touch n a z s) ≤ 1 / (n/16 : ℕ) := by
  have : Nonempty (Sample (n/16) r) := sample_nonempty h
  simp only [touch, position]
  by_cases hj : z.2.1.val < 3
  · simp only [hj,↓reduceDIte]
    let j : Fin 3 := ⟨z.2.1.val,hj⟩
    have hu : Function.Injective (fun b => uSlot n b z.2.2) := by
      intro i k he
      have eq := congrArg Fin.val he
      simp only [uSlot] at eq
      exact Fin.ext (by omega)
    refine (one_position (fun s : Sample (n/16) r => s.1 z.1 j)
      (row_equiv _ _) hu a).trans ?_
    apply one_div_le_one_div_of_le
    · exact Nat.cast_pos.mpr (by have := z.1.isLt; omega)
    · exact_mod_cast (by omega : n/16 ≤ 3*(n/16))
  · simp only [hj,↓reduceDIte]
    have hv : Function.Injective (fun b => vSlot n b z.2.2) := by
      intro i k he
      have eq := congrArg Fin.val he
      simp only [vSlot] at eq
      exact Fin.ext (by omega)
    exact one_position (fun s : Sample (n/16) r => s.2 z.1)
      (column_equiv _) hv a

private theorem touch_nonneg (n : ℕ) (a : Fin n) (z : Index r) (s : Sample (n/16) r) :
    0 ≤ touch n a z s := by
  unfold touch
  split <;> simp

private theorem changed (n : ℕ) (s : Sample (n/16) r) (a b : Fin n)
    (f g : Fin n → Fin n) (h : ∀ i, i ≠ a → i ≠ b → f i = g i)
    (B : Cross (Fin n)) :
    |accept B (f ∘ position n s) - accept B (g ∘ position n s)| ≤
      ∑ z, (touch n a z s + touch n b z s) := by
  have hp (z : Index r) := add_nonneg (touch_nonneg n a z s) (touch_nonneg n b z s)
  by_cases he : ∀ z, f (position n s z) = g (position n s z)
  · rw [show f ∘ position n s = g ∘ position n s from funext he,sub_self,abs_zero]
    exact sum_nonneg fun z _ => hp z
  push Not at he
  obtain ⟨z,hz⟩ := he
  have hh : position n s z = a ∨ position n s z = b :=
    or_iff_not_imp_left.mpr fun ha => by_contra fun hb => hz (h _ ha hb)
  have hl : 1 ≤ touch n a z s + touch n b z s := by
    rcases hh with e | e <;> simp [touch,e] <;> split <;> norm_num
  have hf := accept_bounds B (f ∘ position n s)
  have hg := accept_bounds B (g ∘ position n s)
  refine le_trans ?_ (hl.trans (single_le_sum (fun i _ => hp i) (mem_univ z)))
  rw [abs_le]
  constructor <;> linarith [hf.1,hf.2,hg.1,hg.2]

theorem frequency_difference (hr : 2*r ≤ n/16) (a b : Fin n) (x y : Perm (Fin n))
    (h : ∀ i, i ≠ a → i ≠ b → x i = y i) (B : Cross (Fin n)) :
    |frequency B r x - frequency B r y| ≤ 32*r / (n/16 : ℕ) := by
  let M (s : Sample (n/16) r) := ∑ z, (touch n a z s + touch n b z s)
  have hu : (𝔼 s, M s) ≤ 32*r / (n/16 : ℕ) := by
    unfold M
    rw [expect_sum_comm]
    refine (sum_le_sum fun z _ => (expect_add_distrib _ _ _).le.trans
      (add_le_add (touch_mean hr a z) (touch_mean hr b z))).trans_eq ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    simp only [Index,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [frequency,frequency,← expect_sub_distrib]
  have hh (s : Sample (n/16) r) := abs_le.mp (changed n s a b x y h B)
  apply le_trans _ hu
  rw [abs_le,← expect_neg_distrib]
  exact ⟨expect_le_expect fun s _ => (hh s).1,expect_le_expect fun s _ => (hh s).2⟩

theorem frequency_swap (hn : 16 ≤ n) (hr : 2*r ≤ n/16) (B : Cross (Fin n)) :
    SwapBound (frequency B r) (1024*r / n) := by
  intro x y i j
  have hx (k : Fin n) (hi : k ≠ y.symm i) (hj : k ≠ y.symm j) :
      (x * swap i j * y) k = (x * y) k := by
    have ha : y k ≠ i := fun e => hi (y.eq_symm_apply.mpr e)
    have hb : y k ≠ j := fun e => hj (y.eq_symm_apply.mpr e)
    simp [swap_apply_def,ha,hb]
  refine (frequency_difference hr _ _ _ _ hx B).trans ?_
  have hp : (0:ℝ) < (n/16 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hq : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hle : (n:ℝ) ≤ 32 * (n/16 : ℕ) := by exact_mod_cast (by omega : n ≤ 32 * (n/16))
  rw [div_le_div_iff₀ hp hq]
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by ring)

end ExchangeMinor
