/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # The count for one split of eight vertices

A mixed column has two odd and two even entries. Each of the four cross
pairs of rows contributes at least three unequal pairs, and at least five
when the row parities are not complementary. If two rows on
one side coincide, the difference of the other two is twice a zero-sum
row with an odd coordinate. When no pair of rows has complementary parities
this gives at least 25 successes. The all-odd case only needs the general bound 9.
-/

open Finset

namespace EightTrials

/-- Four integer links, one per face of a tetrahedron. -/
abbrev Row := Fin 4 → ℤ

/-- Integer linking matrix between the two tetrahedral boundaries. -/
abbrev Table := Fin 4 → Row

/-- Lower endpoint of one of the six unordered pairs in a four-set. -/
def lo : Fin 6 → Fin 4 := ![0,0,0,1,1,2]

/-- Upper endpoint in the same enumeration. -/
def hi : Fin 6 → Fin 4 := ![1,2,3,2,3,3]

private def cut (a b : ℤ) : ℕ := if a = b then 0 else 1

private def spread (v : Row) := ∑ i, cut (v (lo i)) (v (hi i))

private theorem spread_formula (v : Row) :
    spread v = cut (v 0) (v 1) + cut (v 0) (v 2) + cut (v 0) (v 3) +
      cut (v 1) (v 2) + cut (v 1) (v 3) + cut (v 2) (v 3) :=
  Fin.sum_univ_six _

private theorem spread_min (v : Row) (h : v 0 + v 1 + v 2 + v 3 = 0)
    (hv : v ≠ 0) : 3 ≤ spread v := by
  have e : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 ∨ v 3 ≠ 0 := by
    by_contra! hn
    exact hv (funext fun j => by fin_cases j <;> simp [hn])
  rw [spread_formula]
  unfold cut
  split_ifs <;> omega

private theorem spread_odd (v : Row) (h : v 0 + v 1 + v 2 + v 3 = 0)
    (j k : Fin 4) (hj : v j % 2 = 1) (hk : v k % 2 = 0) : 5 ≤ spread v := by
  have e : v 0 % 2 = 1 ∨ v 1 % 2 = 1 ∨ v 2 % 2 = 1 ∨ v 3 % 2 = 1 := by
    fin_cases j <;> simp_all
  have f : v 0 % 2 = 0 ∨ v 1 % 2 = 0 ∨ v 2 % 2 = 0 ∨ v 3 % 2 = 0 := by
    fin_cases k <;> simp_all
  rw [spread_formula]
  unfold cut
  split_ifs <;> omega

private def zeroSum (v : Row) : Prop := v 0 + v 1 + v 2 + v 3 = 0

private theorem sub_zeroSum {A B : Row} (a : zeroSum A) (b : zeroSum B) : zeroSum (A - B) := by
  unfold zeroSum at *
  simp only [Pi.sub_apply]
  omega

private def dist (A B : Row) : ℕ := spread (A - B)

private theorem dist_comm (A B : Row) : dist A B = dist B A := by
  unfold dist spread
  apply sum_congr rfl
  intro i _
  simp only [cut, Pi.sub_apply]
  split_ifs <;> omega

private theorem dist_min {A B : Row} (a : zeroSum A) (b : zeroSum B)
    (hne : A ≠ B) : 3 ≤ dist A B :=
  spread_min _ (sub_zeroSum a b) (sub_ne_zero.mpr hne)

private def weight (A : Row) : ℤ := ∑ i, A i % 2

private theorem has_even {A B C D : Row} (h : A+B+C+D = 0)
    (hw : weight A + weight B + weight C + weight D < 8) :
    ∃ k, (A k - B k) % 2 = 0 := by
  by_contra! hnone
  have e (i : Fin 4) : A i % 2 + B i % 2 + C i % 2 + D i % 2 = 2 := by
    have hs := congrFun h i
    simp only [Pi.add_apply,Pi.zero_apply] at hs
    have hn := hnone i
    omega
  unfold weight at hw
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib] at hw
  simp [e] at hw

private theorem cross {A B C D : Row} {j : Fin 4} (h : A+B+C+D = 0)
    (a : zeroSum A) (b : zeroSum B) (hj : A j % 2 ≠ B j % 2)
    {small : Bool} (hw : small → weight A + weight B + weight C + weight D < 8) :
    (if small then 5 else 3) ≤ dist A B := by
  split
  next hs =>
    obtain ⟨k,hk⟩ := has_even h (hw hs)
    exact spread_odd _ (sub_zeroSum a b) j k (by simp only [Pi.sub_apply]; omega) hk
  next =>
    exact dist_min a b fun e => hj (by rw [e])

private theorem equal_side {A C D : Row} {j : Fin 4} (h : A+A+C+D = 0)
    (a : zeroSum A) (c : zeroSum C) (hj : A j % 2 ≠ C j % 2)
    {small : Bool} (hw : small → weight A + weight A + weight C + weight D < 8) :
    (if small then 5 else 3) ≤ dist C D := by
  have e : dist C D = dist A (-C) := by
    unfold dist spread
    apply sum_congr rfl
    intro i _
    have hl := congrFun h (lo i)
    have hh := congrFun h (hi i)
    simp only [cut, Pi.add_apply, Pi.zero_apply, Pi.sub_apply, Pi.neg_apply] at *
    split_ifs <;> omega
  rw [e]
  have nc : zeroSum (-C) := by unfold zeroSum at *; simp only [Pi.neg_apply]; omega
  split
  next hs =>
    obtain ⟨k,hk⟩ := has_even (A := A) (B := C) (C := A) (D := D)
      (by rw [← h]; ac_rfl) (by have := hw hs; omega)
    apply spread_odd _ (sub_zeroSum a nc) j k <;> simp only [Pi.sub_apply,Pi.neg_apply] <;> omega
  next =>
    apply dist_min a nc
    intro he
    have hj' := congrFun he j
    simp only [Pi.neg_apply] at hj'
    omega

private theorem sides {A B C D : Row} {j : Fin 4} (h : A+B+C+D = 0)
    (a : zeroSum A) (b : zeroSum B) (c : zeroSum C) (d : zeroSum D)
    (hj : A j % 2 ≠ C j % 2)
    {small : Bool} (hw : small → weight A + weight B + weight C + weight D < 8) :
    (if small then 5 else 3) ≤ dist A B + dist C D := by
  by_cases ab : A = B
  · subst B
    exact le_add_left (equal_side h a c hj hw)
  by_cases cd : C = D
  · subst D
    refine le_add_right (equal_side (A := C) (C := A) (D := B) (by rw [← h]; ac_rfl)
      c a hj.symm ?_)
    intro hs
    have := hw hs
    omega
  have h₁ := dist_min a b ab
  have h₂ := dist_min c d cd
  split <;> omega

private def total (A B C D : Row) : ℕ :=
  dist A B + dist A C + dist A D + dist B C + dist B D + dist C D

private theorem two_groups {A B C D : Row} {j : Fin 4} (h : A+B+C+D = 0)
    (a : zeroSum A) (b : zeroSum B) (c : zeroSum C) (d : zeroSum D)
    (hj : A j % 2 ≠ C j % 2) (hab : A j % 2 = B j % 2) (hcd : C j % 2 = D j % 2)
    {small : Bool} (hw : small → weight A + weight B + weight C + weight D < 8) :
    5 * (if small then 5 else 3) ≤ total A B C D := by
  have side := sides h a b c d hj hw
  have ac := cross (A := A) (B := C) (C := B) (D := D)
    (by rw [← h]; ac_rfl) a c hj (small := small) (by intro hs; have := hw hs; omega)
  have ad := cross (A := A) (B := D) (C := B) (D := C)
    (by rw [← h]; ac_rfl) a d (j := j) (by omega) (small := small)
    (by intro hs; have := hw hs; omega)
  have bc := cross (A := B) (B := C) (C := A) (D := D)
    (by rw [← h]; ac_rfl) b c (j := j) (by omega) (small := small)
    (by intro hs; have := hw hs; omega)
  have bd := cross (A := B) (B := D) (C := A) (D := C)
    (by rw [← h]; ac_rfl) b d (j := j) (by omega) (small := small)
    (by intro hs; have := hw hs; omega)
  unfold total
  omega

private theorem mixed {A B C D : Row} {j : Fin 4} (h : A+B+C+D = 0)
    (a : zeroSum A) (b : zeroSum B) (c : zeroSum C) (d : zeroSum D)
    (hj : ¬(A j % 2 = B j % 2 ∧ A j % 2 = C j % 2 ∧ A j % 2 = D j % 2))
    {small : Bool} (hw : small → weight A + weight B + weight C + weight D < 8) :
    5 * (if small then 5 else 3) ≤ total A B C D := by
  have e := congrFun h j
  simp only [Pi.add_apply,Pi.zero_apply] at e
  by_cases ab : A j % 2 = B j % 2
  · exact two_groups h a b c d (j := j) (by omega) ab (by omega) hw
  by_cases ac : A j % 2 = C j % 2
  · have eq : total A B C D = total A C B D := by
      unfold total
      rw [dist_comm B C]
      ac_rfl
    rw [eq]
    exact two_groups (by rw [← h]; ac_rfl) a c b d ab ac (by omega)
      (by intro hs; have := hw hs; omega)
  · have eq : total A B C D = total A D B C := by
      unfold total
      rw [dist_comm B D, dist_comm C D]
      ac_rfl
    rw [eq]
    exact two_groups (by rw [← h]; ac_rfl) a d b c ab (by omega) (by omega)
      (by intro hs; have := hw hs; omega)

/-- Row and column sums of an oriented link table vanish. -/
def Balanced (M : Table) : Prop :=
  (∀ i, ∑ j, M i j = 0) ∧ (∀ j, ∑ i, M i j = 0)

/-- The number of odd entries of a table. -/
def odds (M : Table) : ℤ := ∑ i, ∑ j, M i j % 2

/-- The mixed difference for two choices of an unordered pair of faces. -/
def difference (M : Table) (i j : Fin 6) : ℤ :=
  M (lo i) (lo j) - M (hi i) (lo j) - (M (lo i) (hi j) - M (hi i) (hi j))

/-- Number of nonzero mixed differences among the 36 choices of two pairs. -/
def successes (M : Table) : ℕ := ∑ i, ∑ j, if difference M i j = 0 then 0 else 1

private theorem successes_formula (M : Table) :
    successes M = total (M 0) (M 1) (M 2) (M 3) := by
  simp only [successes,difference,sub_eq_zero]
  exact Fin.sum_univ_six _

private theorem successes_flip (M : Table) : successes (flip M) = successes M := by
  unfold successes
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have eq : difference (flip M) j i = difference M i j := by
    simp only [difference,flip]
    omega
  rw [eq]

private theorem balanced_rows {M : Table} (h : Balanced M) :
    ∀ i, zeroSum (M i) := by
  intro i
  exact (Fin.sum_univ_four _).symm.trans (h.1 i)

private theorem balanced_cols {M : Table} (h : Balanced M) :
    M 0 + M 1 + M 2 + M 3 = 0 := by
  ext j
  exact (Fin.sum_univ_four _).symm.trans (h.2 j)

private theorem column_bound {M : Table} (h : Balanced M)
    {j i i' : Fin 4} (hj : M i j % 2 ≠ M i' j % 2)
    {small : Bool} (hw : small → odds M < 8) :
    5 * (if small then 5 else 3) ≤ successes M := by
  rw [successes_formula]
  have r := balanced_rows h
  apply mixed (balanced_cols h) (r 0) (r 1) (r 2) (r 3) (j := j)
  · intro e
    have eq (k : Fin 4) : M 0 j % 2 = M k j % 2 := by
      fin_cases k
      · rfl
      · exact e.1
      · exact e.2.1
      · exact e.2.2
    exact hj ((eq i).symm.trans (eq i'))
  intro hs
  have hh := hw hs
  rwa [odds, Fin.sum_univ_four] at hh

/-- A table with nonconstant parity has at least fifteen successes.
With fewer than eight odd entries the lower bound improves to twenty-five. -/
theorem successes_mixed {M : Table} (h : Balanced M)
    {i j k l : Fin 4} (hm : M i j % 2 ≠ M k l % 2)
    {small : Bool} (hw : small → odds M < 8) :
    5 * (if small then 5 else 3) ≤ successes M := by
  by_cases he : M i j % 2 = M k j % 2
  · rw [← successes_flip]
    have aux : odds (flip M) = odds M := sum_comm
    exact column_bound (M := flip M) ⟨h.2,h.1⟩ (i := j) (i' := l) (j := k)
      (he ▸ hm) (by rw [aux]; exact hw)
  exact column_bound h he hw

private theorem at_least_three {A B : Row} (a : zeroSum A) (b : zeroSum B) (j : Fin 4) :
    3 * cut (A j) (B j) ≤ dist A B := by
  unfold cut
  split
  · simp
  next e => simpa using dist_min a b (fun h => e (by rw [h]))

/-- Any nonzero entry forces at least nine successes. -/
theorem successes_active {M : Table} (h : Balanced M) {i j : Fin 4} (he : M i j ≠ 0) :
    9 ≤ successes M := by
  have r := balanced_rows h
  have hne : flip M j ≠ 0 := fun u => he (congrFun u i)
  have hs := spread_min _ (balanced_rows (M := flip M) ⟨h.2,h.1⟩ j) hne
  rw [successes_formula]
  rw [spread_formula] at hs
  simp only [flip] at hs
  have ab := at_least_three (r 0) (r 1) j
  have ac := at_least_three (r 0) (r 2) j
  have ad := at_least_three (r 0) (r 3) j
  have bc := at_least_three (r 1) (r 2) j
  have bd := at_least_three (r 1) (r 3) j
  have cd := at_least_three (r 2) (r 3) j
  unfold total
  omega

private theorem some_odd {M : Table} (h : 0 < odds M) :
    ∃ i j, M i j % 2 = 1 := by
  by_contra! e
  have aux (i j : Fin 4) : M i j % 2 = 0 := by have := e i j; omega
  simp [odds,aux] at h

private theorem some_even {M : Table} (h : odds M < 16) :
    ∃ i j, M i j % 2 = 0 := by
  by_contra! e
  have aux (i j : Fin 4) : M i j % 2 = 1 := by have := e i j; omega
  simp [odds,aux] at h

private theorem weight_bound {v : Row} (h : zeroSum v) {j : Fin 4}
    (hj : v j % 2 = 1) : 2 ≤ weight v := by
  unfold zeroSum at h
  rw [weight,Fin.sum_univ_four]
  fin_cases j <;> norm_num at hj <;> omega

private theorem another {v : Row} (h : zeroSum v) {j : Fin 4}
    (hj : v j % 2 = 1) : ∃ k, k ≠ j ∧ v k % 2 = 1 := by
  by_contra! hn
  have h₀ := weight_bound h hj
  have aux (k : Fin 4) : v k % 2 = if k = j then 1 else 0 := by
    split
    next e => rwa [e]
    next e => have := hn k e; omega
  simp [weight,aux] at h₀

theorem odds_min {M : Table} (h : Balanced M) (ha : 0 < odds M) : 4 ≤ odds M := by
  obtain ⟨i,j,ho⟩ := some_odd ha
  obtain ⟨k,hk,ho'⟩ := another (balanced_rows (M := flip M) ⟨h.2,h.1⟩ j) (j := i) ho
  have hp := weight_bound (balanced_rows h i) ho
  have hq := weight_bound (balanced_rows h k) (j := j) ho'
  change 4 ≤ ∑ a, weight (M a)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ {k,i})
    (fun a _ _ => sum_nonneg fun j _ => Int.emod_nonneg _ (by norm_num)))
  rw [sum_pair hk]
  omega

/-- The two linear inequalities used to sum over the active splits. -/
theorem successes_bounds {M : Table} (h : Balanced M) (ha : 0 < odds M) :
    9 ≤ (successes M : ℤ) ∧ 70 ≤ 2 * (successes M : ℤ) + 5 * odds M ∧
      84 ≤ 4 * (successes M : ℤ) + 3 * odds M := by
  obtain ⟨i,j,ho⟩ := some_odd ha
  have hlo := odds_min h ha
  have hm := successes_active h (i := i) (j := j) (by omega)
  by_cases small : odds M < 16
  · obtain ⟨k,l,he⟩ := some_even small
    have hn : M i j % 2 ≠ M k l % 2 := by omega
    by_cases tiny : odds M < 8
    · have h₁ := successes_mixed h hn (small := true) (fun _ => tiny)
      simp only [ite_true] at h₁
      omega
    · have h₂ := successes_mixed h hn (small := false) (by simp)
      simp only [Bool.false_eq_true, ite_false] at h₂
      omega
  omega

end EightTrials
