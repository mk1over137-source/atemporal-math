/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this proof.
-/
import PetalRecurrence

/-! # Kernel evaluations of the signed recurrence through thirteen petals -/

namespace PetalValues

open Finset PetalCyclic PetalRecurrence

/-- Candidate values. Only odd indices below a given step enter its right hand side. -/
private def table : ℕ → ℕ
  | 1 => 1
  | 3 => 6
  | 5 => 110
  | 7 => 3934
  | 9 => 223470
  | 11 => 17896406
  | 13 => 1871944750
  | _ => 0

private def row (N : ℕ) : ℤ :=
  2*N - ∑ j ∈ range (N-1), (-1:ℤ)^(N-(j+1)) * (term table N (j+1) : ℤ)

private theorem table_step {N : ℕ} (hle : 3 ≤ N) (hge : N ≤ 13) (ho : Odd N) :
    row N = table N := by
  rw [Nat.odd_iff] at ho
  have h : N = 3 ∨ N = 5 ∨ N = 7 ∨ N = 9 ∨ N = 11 ∨ N = 13 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem term_eq {N t : ℕ} (ht : t < N)
    (ih : ∀ s < N, Odd s → F s = table s) :
    term F N t = term table N t := by
  unfold term
  congr 2
  apply sum_congr rfl
  intro s hs
  rw [mem_range] at hs
  split
  · rename_i ho
    rw [ih s (by omega) ho]
  · rfl

/-- Each row uses only earlier proved values and the exact integer recurrence. -/
private theorem table_correct (N : ℕ) (h : N ≤ 13) (ho : Odd N) : F N = table N := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases hN : N = 1
    · subst N
      exact PetalRecurrence.one
    have hl : 3 ≤ N := by rw [Nat.odd_iff] at ho; omega
    apply Int.ofNat_inj.mp
    rw [step N hl ho, ← table_step hl h ho, row]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [term_eq (show j+1 < N by omega) (fun s hs => ih s hs (by omega))]

/-- Counts of labelled permutations under cyclic adjacency in both orders. -/
theorem values :
    F 1 = 1 ∧ F 3 = 6 ∧ F 5 = 110 ∧ F 7 = 3934 ∧ F 9 = 223470 ∧
      F 11 = 17896406 ∧ F 13 = 1871944750 := by
  exact ⟨PetalRecurrence.one, table_correct 3 (by decide) (by decide),
    table_correct 5 (by decide) (by decide), table_correct 7 (by decide) (by decide),
    table_correct 9 (by decide) (by decide), table_correct 11 (by decide) (by decide),
    table_correct 13 (by decide) (by decide)⟩


end PetalValues

