/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import EightTrialsFaces
import EightTrials
import Mathlib.Tactic.Ring

/-! # Aggregating the eight-vertex face tables

Write N i for the closed neighborhood of a split. Expanding one sum of
squares in the integer-valued coverage function gives the spectral bound
without real matrices or a square root. Counting successes then uses the
two local inequalities and the 28 parity witnesses counted in both directions.
-/

open Finset

namespace EightTrials

/-- The unordered partitions of eight labels into two groups of four. -/
abbrev Split := Fin 35

/-- Each closed neighborhood has 17 vertices and any two distinct ones
have eight vertices in common. -/
def Common (N : Split → Finset Split) : Prop :=
  ∀ i j, (#(N i ∩ N j) : ℤ) = 8 + if i = j then 9 else 0

private def height (S : Finset Split) : ℤ := #S

private def coverage (N : Split → Finset Split) (S : Finset Split) (t : Split) : ℤ :=
  ∑ i ∈ S, if t ∈ N i then 1 else 0

private theorem degree {N : Split → Finset Split} (h : Common N) (i : Split) :
    (#(N i) : ℤ) = 17 := by
  simpa using h i i

private theorem first_moment {N : Split → Finset Split} (h : Common N) (S : Finset Split) :
    ∑ t, coverage N S t = 17 * height S := by
  unfold coverage
  rw [sum_comm]
  simp [degree h, height, mul_comm]

private theorem common_pair {N : Split → Finset Split} (h : Common N) (i j : Split) :
    (∑ t, (if t ∈ N i then 1 else 0 : ℤ) * (if t ∈ N j then 1 else 0)) =
      8 + if i = j then 9 else 0 := by
  rw [← h i j]
  simp only [ite_mul, one_mul, zero_mul, ← ite_and, ← mem_inter, sum_boole]
  simp
  congr 1
  ext
  simp

private theorem second_moment {N : Split → Finset Split} (h : Common N) (S : Finset Split) :
    ∑ t, coverage N S t ^ 2 = 9 * height S + 8 * height S ^ 2 := by
  unfold coverage
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  simp only [common_pair h, sum_add_distrib, sum_const, nsmul_eq_mul]
  have e : ∑ i ∈ S, ∑ j ∈ S, (if j = i then (9 : ℤ) else 0) = #S * (9 : ℤ) := by
    simp
  rw [e]
  unfold height
  ring

private theorem square_bound {N : Split → Finset Split} (h : Common N) (S : Finset Split) :
    5 * (∑ i ∈ S, coverage N S i) ≤ 15 * height S + 2 * height S ^ 2 := by
  let d := coverage N S
  let u := height S
  have step (i : Split) : 150 * (if i ∈ S then d i else 0) ≤
      25 * d i ^ 2 + (if i ∈ S then 225 + 60 * u else 0) + 4 * u ^ 2 - 20 * u * d i := by
    split
    · nlinarith [sq_nonneg (5 * d i - 15 - 2 * u)]
    · nlinarith [sq_nonneg (5 * d i - 2 * u)]
  have bound := sum_le_sum (s := univ) fun i _ => step i
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_filter,
    sum_const, nsmul_eq_mul, filter_mem_eq_inter, univ_inter, card_univ, Fintype.card_fin,
    d, first_moment h, second_moment h, u] at bound
  unfold height at *
  norm_num at bound
  linarith

private theorem spectral {N : Split → Finset Split} (h : Common N) (S : Finset Split) :
    5 * (∑ i ∈ S, (#(S ∩ N i) : ℤ)) ≤ 15 * (#S : ℤ) + 2 * (#S : ℤ)^2 := by
  have e : (∑ i ∈ S, (#(S ∩ N i) : ℤ)) = ∑ i ∈ S, coverage N S i := by
    unfold coverage
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_boole,filter_mem_eq_inter]
  rw [e]
  exact square_bound h S

/-- Splits having some odd link. -/
def active (M : Split → Table) : Finset Split := {i | 0 < odds (M i)}

private theorem degree_bound {N : Split → Finset Split} (h : Common N)
    {M : Split → Table} (hdeg : ∀ i ∈ active M, odds (M i) + 1 ≤
      (#(active M ∩ N i) : ℤ)) :
    5 * (∑ i ∈ active M, odds (M i)) ≤
      10 * (#(active M) : ℤ) + 2 * (#(active M) : ℤ) ^ 2 := by
  have b := sum_le_sum hdeg
  rw [sum_add_distrib, sum_const,nsmul_eq_mul] at b
  linarith [spectral h (active M)]

private theorem numeric (h d c : ℤ) (hn : 0 ≤ h) (hl : 56 ≤ d)
    (hu : 5*d ≤ 10*h + 2*h^2) (hc : 9*h ≤ c)
    (h₁ : 70*h ≤ 2*c + 5*d) (h₂ : 84*h ≤ 4*c + 3*d) : 200 ≤ c := by
  have ten : 10 ≤ h := by
    by_contra! ht
    have le : h ≤ 9 := by omega
    nlinarith [mul_nonneg hn (sub_nonneg.mpr le)]
  by_cases first : h ≤ 20
  · nlinarith [mul_nonneg (sub_nonneg.mpr ten) (sub_nonneg.mpr first)]
  by_cases second : h ≤ 22
  · have h' : h = 21 ∨ h = 22 := by omega
    rcases h' with rfl | rfl <;> norm_num at hu <;> omega
  omega

private theorem aggregate {N : Split → Finset Split} (h : Common N)
    {M : Split → Table} (hb : ∀ i, Balanced (M i))
    (hdeg : ∀ i ∈ active M, odds (M i) + 1 ≤ (#(active M ∩ N i) : ℤ))
    (hm : 56 ≤ ∑ i ∈ active M, odds (M i)) :
    200 ≤ ∑ i ∈ active M, (successes (M i) : ℤ) := by
  have step (i : Split) (hi : i ∈ active M) :=
    successes_bounds (hb i) (mem_filter.mp hi).2
  apply numeric _ _ _ (Int.natCast_nonneg _) hm (degree_bound h hdeg)
  · simpa [mul_comm] using sum_le_sum (s := active M) fun i hi => (step i hi).1
  · have b := sum_le_sum (s := active M) fun i hi => (step i hi).2.1
    rw [sum_const,nsmul_eq_mul,mul_comm,sum_add_distrib,← mul_sum,← mul_sum] at b
    exact b
  · have b := sum_le_sum (s := active M) fun i hi => (step i hi).2.2
    rw [sum_const,nsmul_eq_mul,mul_comm,sum_add_distrib,← mul_sum,← mul_sum] at b
    exact b

/-- Rearranging the eight positions by one split and one pair on either side. -/
abbrev Choice := Split × Fin 6 × Fin 6

/-- The incidence data of the local link tables. -/
structure Incidence (N : Split → Finset Split) (M : Split → Table) : Prop where
  /-- Vanishing oriented tetrahedral boundaries. -/
  balanced : ∀ i, Balanced (M i)
  /-- An odd entry leads to a different active neighbor. -/
  degree : ∀ i ∈ active M, odds (M i) + 1 ≤ (#(active M ∩ N i) : ℤ)
  /-- Odd link witnesses counted at their two incident splits. -/
  mass : 56 ≤ ∑ i ∈ active M, odds (M i)

/-- The complete integer lower bound before division by 35 times 36. -/
theorem two_hundred {N : Split → Finset Split} (hn : Common N)
    {M : Split → Table} (hm : Incidence N M) : 200 ≤ ∑ i, successes (M i) := by
  have h := aggregate hn hm.balanced hm.degree hm.mass
  have e : 200 ≤ ∑ i ∈ active M, successes (M i) := by exact_mod_cast h
  exact e.trans (sum_le_sum_of_subset (subset_univ (active M)))

/-- The face experiment yields a valid sequence of permutation trials from
a local link table representing every reshuffled sample. -/
theorem of_incidence {n : ℕ} {N : Split → Finset Split} (hn : Common N)
    (R : Choice → Equiv.Perm (Fin 8)) (good : (Fin 8 ↪ Fin n) → Bool)
    (hm : ∀ e : Fin 8 ↪ Fin n, ∃ M : Split → Table, Incidence N M ∧
      ∀ d : Choice, good ((R d).toEmbedding.trans e) ↔
        difference (M d.1) d.2.1 d.2.2 ≠ 0) :
    FiniteAtoms.Trials (count good) (n/8) FiniteAtoms.rate := by
  apply trials (R := R)
  intro e
  obtain ⟨M,h,hg⟩ := hm e
  have eq : #{d | good ((R d).toEmbedding.trans e)} = ∑ i, successes (M i) := by
    simp only [card_filter,Fintype.sum_prod_type,hg,ne_eq,ite_not,successes]
  rw [eq]
  have hrate : FiniteAtoms.rate.val * Fintype.card Choice = 200 := by
    norm_num [FiniteAtoms.rate,Choice,Split]
  rw [hrate]
  exact_mod_cast two_hundred hn h

end EightTrials
