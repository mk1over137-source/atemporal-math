/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import ShufflePairCore

/-! # The signed sixfold identity for an ordered collection of groups -/

namespace ShuffleCS
open Equiv Finset Trigap
open scoped BigOperators
noncomputable section

variable {I A D : Type*} [LinearOrder I] {n : ℕ}

theorem earlier_ab (s t : I → Bool) (i j : I) :
    earlier s t i j 0 1 ↔ i < j ∨ (i = j ∧ s i = false) := by
  by_cases h : i = j
  · subst j
    cases hs : s i <;> cases ht : t i <;> simp [earlier,listRank,hs,ht]
  · simp [earlier,h]

theorem earlier_ac (s t : I → Bool) (i k : I) :
    earlier s t i k 0 2 ↔ i < k ∨ (i = k ∧ t i = false) := by
  by_cases h : i = k
  · subst k
    cases hs : s i <;> cases ht : t i <;> simp [earlier,listRank,hs,ht]
  · simp [earlier,h]

theorem earlier_bc (s t : I → Bool) (j k : I) :
    earlier s t j k 1 2 ↔ j < k ∨ (j = k ∧ t j = false) := by
  by_cases h : j = k
  · subst k
    cases hs : s j <;> cases ht : t j <;> simp [earlier,listRank,hs,ht]
  · simp [earlier,h]

variable (l : Fin n → Fin n → ℝ) (m : Fin n → D → ℝ)

/-- Separate groups for A and B remove dependence on the first vector. -/
theorem opposite_ab (s s' t : I → Bool) {i j : I} (h : i ≠ j)
    (k : I) (a b c : Fin n) (d : D) :
    opposite l m s t i j k a b c d = opposite l m s' t i j k a b c d := by
  simp [opposite,earlier_ab,earlier_ac,earlier_bc,h]

/-- If A and B share a group and C lies outside, moving C within its
own group has no effect on the selected triple. -/
theorem opposite_c (s t t' : I → Bool) {i k : I} (h : i ≠ k)
    (a b c : Fin n) (d : D) :
    opposite l m s t i i k a b c d = opposite l m s t' i i k a b c d := by
  simp [opposite,earlier_ab,earlier_ac,earlier_bc,h]

/-- In one group all four cases reduce to the two entries of the table. -/
theorem opposite_same (hl : ∀ i j, l i j = l j i) (s t : I → Bool)
    (i : I) (a b c : Fin n) (d : D) :
    opposite l m s t i i i a b c d =
      entry (l a c * m b d) (l b c * m a d) (s i) (t i) := by
  cases hs : s i <;> cases ht : t i <;>
    simp [opposite,earlier_ab,earlier_ac,earlier_bc,hs,ht,entry,hl c a,hl c b]

/-- Exact determinant on the common group. Every other term vanishes
before any averaging. -/
theorem opposite_difference (hl : ∀ i j, l i j = l j i)
    (s t : (I → Bool) × (I → Bool)) (i j k : I) (a b c : Fin n) (d : D) :
    (opposite l m s.1 t.1 i j k a b c d - opposite l m s.2 t.1 i j k a b c d) -
    (opposite l m s.1 t.2 i j k a b c d - opposite l m s.2 t.2 i j k a b c d) =
      if j = i then
        if k = i then change s i * change t i * (2 * (l a c * m b d - l b c * m a d))
        else 0
      else 0 := by
  by_cases hij : j = i
  · subst j
    by_cases hik : k = i
    · subst k
      simp only [ite_true,opposite_same l m hl]
      exact entry_difference (l a c * m b d) (l b c * m a d)
        (s.1 i,s.2 i) (t.1 i,t.2 i)
    · simp only [ite_true,ite_eq_right hik,opposite_c l m _ t.1 t.2 (Ne.symm hik),sub_self]
  · simp only [ite_eq_right hij,opposite_ab l m s.1 s.2 _ (Ne.symm hij),sub_self]

/-- From the crossing products at fixed order to the grouped sixfold
identity. The frequency r and the final role are shared by all groups. -/
theorem mixed_pairs [Fintype I] [Fintype A] [Fintype D] (e : Fin 3 × I × A ↪ Fin n)
    (π : Perm (Fin n)) (l : Fin n → Fin n → ℝ) (m : Fin n → D → ℝ)
    (hl : ∀ i j, l i j = l j i) (f : Input A A A D I → ℝ)
    (p : Sample A A A D I) (r : ℝ)
    (hf : ∀ s t, four f p s t = fourthSum e π l m p s t) :
    r * mixed f p = grouped (fun d => table (pairTensor l m r d) e π) p := by
  rw [mixed_eq]
  dsimp only
  simp only [hf,fourthSum,← sum_sub_distrib,← mul_sub]
  simp only [opposite_difference l m hl p.2.2.2.2.1 p.2.2.2.2.2]
  simp only [Fintype.sum_prod_type,mul_ite,mul_zero,sum_ite_irrel,sum_const_zero,
    sum_ite_eq',mem_univ,ite_true]
  simp only [grouped,form,table,pairTensor,mul_sum,sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun a _ =>
    sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  ring

end
end ShuffleCS
