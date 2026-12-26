/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The proportion of overlapping index sets -/

namespace BlockSampling
open Finset
noncomputable section

/-- Sets of d records out of N. -/
def choices (N d : ℕ) := (univ : Finset (Fin N)).powersetCard d

theorem choices_card (N d : ℕ) : (choices N d).card = N.choose d := by
  simp [choices]

theorem mem_choices {N d : ℕ} {s : Finset (Fin N)} : s ∈ choices N d ↔ s.card = d := by
  simp [choices]

private theorem incidence {N d : ℕ} (i : Fin N) :
    (∑ t ∈ choices N d, if i ∈ t then (1:ℝ) else 0) =
      (N.choose d : ℝ)*d/N := by
  cases d with
  | zero => simp [choices]
  | succ k =>
    have he : ∀ t : Finset (Fin N), i ∈ t ↔ ({i} : Finset _) ⊆ t :=
      fun _ => singleton_subset_iff.symm
    simp_rw [he]
    rw [←sum_filter, sum_const, nsmul_eq_mul, mul_one, choices,card_filter_powersetCard_subset _ _ _
      (subset_univ _) (by simp),card_univ,Fintype.card_fin,card_singleton,Nat.add_sub_cancel]
    have hn : 0 < N := Nat.zero_lt_of_lt i.isLt
    have hm : N * (N-1).choose k = N.choose (k+1)*(k+1) := by
      simpa only [Nat.sub_add_cancel hn] using Nat.add_one_mul_choose_eq (N-1) k
    apply (eq_div_iff ((Nat.cast_pos.mpr hn : (0:ℝ) < N).ne')).mpr
    rw [mul_comm]
    exact_mod_cast hm

private theorem overlap_one {N : ℕ} (s t : Finset (Fin N)) :
    (if Disjoint s t then (0:ℝ) else 1) ≤
      ∑ i ∈ s, if i ∈ t then (1:ℝ) else 0 := by
  have h (i : Fin N) : (0:ℝ) ≤ if i ∈ t then 1 else 0 := by split <;> simp
  split
  · exact sum_nonneg fun i _ => h i
  · rename_i hst
    obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp hst
    exact le_trans (by simp [hj]) (single_le_sum (f := fun i =>
      if i ∈ t then (1:ℝ) else 0) (fun i _ => h i) hi)

/-- The fraction of all d-subsets meeting a given d-subset is at most d²/N. -/
theorem overlap {N d : ℕ} {s : Finset (Fin N)} (hs : s ∈ choices N d) :
    (∑ t ∈ choices N d, if Disjoint s t then (0:ℝ) else 1) ≤
      (N.choose d:ℝ) * ((d:ℝ)^2/N) := by
  apply le_trans (sum_le_sum (fun t _ => overlap_one s t))
  rw [sum_comm]
  simp_rw [incidence]
  rw [sum_const,nsmul_eq_mul,mem_choices.mp hs]
  exact le_of_eq (by ring)

end
end BlockSampling
