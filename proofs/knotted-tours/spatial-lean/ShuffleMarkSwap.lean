/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import ShuffleMark
import MinorTail

/-! # Concentration of the sampled fraction of marked triples -/
open Finset Equiv Trigap
open scoped BigOperators
namespace ShuffleCS
noncomputable section
variable {I A : Type*} [Fintype I] [Fintype A] [Nonempty I] [Nonempty A] {n : ℕ}

variable (M : ℝ) (t : Fin n → Fin n → Fin n → ℝ) (e : Fin 3 × I × A ↪ Fin n)

omit [Fintype I] [Fintype A] [Nonempty I] [Nonempty A] in
private theorem score_swap (s : I × A × A × A) (x y : Perm (Fin n)) (a b : Fin n) :
    |score M t ((x * swap a b * y) ∘ triple e s) - score M t ((x*y) ∘ triple e s)| ≤
      ∑ j, ((if triple e s j = y.symm a then (1:ℝ) else 0) +
        (if triple e s j = y.symm b then (1:ℝ) else 0)) := by
  by_cases h : ∀ j, y (triple e s j) ≠ a ∧ y (triple e s j) ≠ b
  · have eq : (x * swap a b * y) ∘ triple e s = (x*y) ∘ triple e s := by
      ext j
      simp [swap_apply_def,(h j).1,(h j).2]
    rw [eq,sub_self,abs_zero]
    apply sum_nonneg
    intros
    split_ifs <;> norm_num
  push Not at h
  obtain ⟨j,hj⟩ := h
  apply le_trans (b := (1:ℝ))
  · unfold score
    split_ifs <;> norm_num
  apply le_trans _ (single_le_sum (fun i _ => by split_ifs <;> norm_num) (mem_univ j))
  by_cases ha : y (triple e s j) = a
  · rw [ite_eq_left (y.eq_symm_apply.mpr ha)]
    split <;> norm_num
  rw [ite_eq_left (y.eq_symm_apply.mpr (hj ha))]
  split <;> norm_num

theorem fraction_swap (hn : n ≤ 6 * Fintype.card I * Fintype.card A) :
    ExchangeMinor.SwapBound (fraction M t e) (36/n) := by
  intro x y a b
  let f (s : I × A × A × A) := ∑ j, ((if triple e s j = y.symm a then (1:ℝ) else 0) +
        (if triple e s j = y.symm b then (1:ℝ) else 0))
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr
    (Fin.pos (e (Classical.arbitrary _)))
  have hu : (𝔼 s, f s) ≤ 36/n := by
    unfold f
    rw [expect_sum_comm]
    refine (sum_le_sum fun j _ => (expect_add_distrib _ _ _).le.trans
      (add_le_add (hit_at e j (y.symm a)) (hit_at e j (y.symm b)))).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,← add_div,← mul_div_assoc]
    rw [div_le_div_iff₀ (by positivity) hp]
    have ht : (n:ℝ) ≤ 6 * Fintype.card I * Fintype.card A := by exact_mod_cast hn
    push_cast
    linarith
  rw [fraction,fraction,← expect_sub_distrib]
  refine le_trans ?_ hu
  rw [abs_le,← expect_neg_distrib]
  exact ⟨expect_le_expect fun s _ => (abs_le.mp (score_swap M t e s x y a b)).1,
    expect_le_expect fun s _ => (abs_le.mp (score_swap M t e s x y a b)).2⟩

end
end ShuffleCS
