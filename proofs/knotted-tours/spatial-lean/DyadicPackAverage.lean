/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import DyadicPackBudget

/-! # Weighted independent sampling and simultaneous retention -/

namespace DyadicPack

open Finset
open scoped BigOperators
noncomputable section

/-- An arbitrary finite probability law. -/
structure Law (I : Type*) [Fintype I] where
  /-- Probability assigned to one outcome. -/
  mass : I → ℝ
  nonnegative : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1

namespace Law

variable {I : Type*} [Fintype I] {r : ℕ}

/-- Weighted expectation. -/
def avg (w : Law I) (f : I → ℝ) : ℝ := ∑ i, w.mass i * f i

/-- Product law of r independent draws, allowing repetitions. -/
def iid (w : Law I) (r : ℕ) : Law (Fin r → I) where
  mass s := ∏ i, w.mass (s i)
  nonnegative _ := prod_nonneg fun _ _ => w.nonnegative _
  total := by
    rw [← Fintype.prod_sum (κ := fun _ : Fin r => I) (fun _ i => w.mass i)]
    simp [w.total]

theorem const (w : Law I) (c : ℝ) : w.avg (fun _ => c) = c := by
  rw [avg,← sum_mul,w.total,one_mul]

theorem mono (w : Law I) {f g : I → ℝ} (h : ∀ x, f x ≤ g x) : w.avg f ≤ w.avg g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (w.nonnegative _)

theorem marginal (w : Law I) (i : Fin r) (f : I → ℝ) :
    (w.iid r).avg (fun s => f (s i)) = w.avg f := by
  let g (j : Fin r) (a : I) := w.mass a * if i = j then f a else 1
  have he (j) : ∑ a, g j a = if i = j then w.avg f else 1 := by
    by_cases h : i = j
    · simp [g,h,avg]
    simp [g,h,w.total]
  have hf (s : Fin r → I) : ∏ j, g j (s j) = (w.iid r).mass s * f (s i) := by
    unfold g
    rw [prod_mul_distrib,prod_ite_eq]
    simp [iid]
  have hh := Fintype.prod_sum g
  simp only [he,hf,prod_ite_eq,mem_univ,↓reduceIte] at hh
  exact hh.symm

/-- Uniform draws from the finite column index set. -/
def uniform (N : ℕ) (hN : 0 < N) : Law (Fin N) where
  mass _ := 1 / N
  nonnegative _ := by positivity
  total := by
    simp [ne_of_gt hN]

theorem uniform_avg {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) :
    (uniform N hN).avg f = 𝔼 j, f j := by
  simp only [avg,uniform,← mul_sum,expect_eq_sum_div_card,card_univ,Fintype.card_fin]
  ring

theorem uniform_iid {N : ℕ} (hN : 0 < N) (f : (Fin r → Fin N) → ℝ) :
    ((uniform N hN).iid r).avg f = 𝔼 j, f j := by
  simp only [avg,iid,uniform,prod_const,card_univ,Fintype.card_fin,← mul_sum,
    expect_eq_sum_div_card,Fintype.card_fun,Nat.cast_pow,one_div,inv_pow]
  ring

end Law

variable {I Ω : Type*} {r : ℕ}

open scoped Classical in
/-- Unit mass indicator of an adverse event. -/
def flag (P : Prop) : ℝ := if P then 1 else 0

theorem flag_nonneg (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> simp

theorem flag_le (P : Prop) : flag P ≤ 1 := by unfold flag; split <;> simp

open scoped Classical in
/-- Retain tests on which every sampled index is successful. -/
def kept (U : Finset Ω) (F : Ω → I → Prop) (s : Fin r → I) : Finset Ω :=
  U.filter fun x => ∀ i, F x (s i)

open scoped Classical in
theorem kept_iff {U : Finset Ω} {F : Ω → I → Prop} {s : Fin r → I} {x : Ω} :
    x ∈ kept U F s ↔ x ∈ U ∧ ∀ i, F x (s i) := mem_filter

/-- Total number of missed inequalities over all tests. -/
def misses (U : Finset Ω) (F : Ω → I → Prop) (s : Fin r → I) : ℝ :=
  ∑ x ∈ U, ∑ i, flag (¬ F x (s i))

theorem kept_size (U : Finset Ω) (F : Ω → I → Prop) (s : Fin r → I) :
    (#U:ℝ) ≤ #(kept U F s) + misses U F s := by
  classical
  have hu (x) (_ : x ∈ U) : (1:ℝ) ≤ (if ∀ i, F x (s i) then 1 else 0) +
      ∑ i, flag (¬ F x (s i)) := by
    split
    · exact le_add_of_nonneg_right (sum_nonneg fun i _ => flag_nonneg _)
    next h =>
      push Not at h
      obtain ⟨i,hi⟩ := h
      rw [zero_add]
      refine le_trans ?_ (single_le_sum (fun j _ => flag_nonneg (¬ F x (s j))) (mem_univ i))
      simp [flag,hi]
  have he := sum_le_sum hu
  rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,sum_boole] at he
  exact he

theorem misses_mean [Fintype I] (w : Law I) (U : Finset Ω) (F : Ω → I → Prop) {ε : ℝ}
    (h : ∀ x ∈ U, w.avg (fun i => flag (¬ F x i)) ≤ ε) :
    (w.iid r).avg (misses U F) ≤ #U * (r*ε) := by
  unfold misses
  change (∑ s : Fin r → I, (w.iid r).mass s * _) ≤ _
  simp only [mul_sum]
  rw [sum_comm]
  have hi (x) (hx : x ∈ U) : (∑ s : Fin r → I, ∑ i, (w.iid r).mass s *
      flag (¬ F x (s i))) ≤ r*ε := by
    rw [sum_comm]
    have hl (i : Fin r) (_ : i ∈ univ) := (w.marginal i
      (fun j => flag (¬ F x j))).le.trans (h x hx)
    have hg := sum_le_sum hl
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hg
    exact hg
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hi

end
end DyadicPack
