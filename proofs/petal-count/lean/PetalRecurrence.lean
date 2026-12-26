/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed the Lean proof.
-/
import PetalBlocks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # Exact signed recurrence for labelled cancellable words -/

namespace PetalRecurrence

open Finset PetalCyclic PetalMarks PetalSeries PetalBlocks

/-- Integer form of the contribution with t blocks, before applying the sign. -/
def term (f : ℕ → ℕ) (N t : ℕ) : ℕ :=
  N^2 * (∑ s ∈ range (t+1), if Odd s then
    t.choose s * (t.factorial / s.factorial) * f s * coeffRun N t s else 0) / t^2

theorem one : F 1 = 1 := by
  classical
  have hw : ∀ w : Equiv.Perm (Fin 1), Cancellable w := by
    intro w
    change Wins (ranks w) univ 0
    rw [Wins,card_univ,Fintype.card_fin]
  unfold F
  rw [filter_true_of_mem (fun w _ => hw w),card_univ,Fintype.card_perm,Fintype.card_fin]
  rfl

theorem exact_div (N t : ℕ) [NeZero N] (h : 3 ≤ N) (ht : 0 < t) (hle : t ≤ N) :
    term F N t = marked N (N-t) := by
  rw [term, ← marked_blocks N t h ht hle, Nat.mul_div_cancel_left _ (Nat.pow_pos ht)]

theorem last (N : ℕ) (h : 3 ≤ N) : term F N N = F N := by
  let : NeZero N := ⟨by omega⟩
  rw [exact_div N N h (by omega) le_rfl, Nat.sub_self, marked_zero]

theorem recurrence (N : ℕ) (h : 3 ≤ N) (ho : Odd N) :
    (2:ℤ) * N = ∑ j ∈ range N, (-1:ℤ)^(N-(j+1)) * (term F N (j+1) : ℤ) := by
  let : NeZero N := ⟨by omega⟩
  rw [proper_sum h ho]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [exact_div N (j+1) h (by omega) hj]

theorem step (N : ℕ) (h : 3 ≤ N) (ho : Odd N) :
    (F N : ℤ) = 2*N - ∑ j ∈ range (N-1), (-1:ℤ)^(N-(j+1)) * (term F N (j+1) : ℤ) := by
  have he := recurrence N h ho
  have hs : N-1+1 = N := by omega
  rw [← hs] at he
  rw [sum_range_succ] at he
  rw [hs, Nat.sub_self, pow_zero, one_mul, last N h] at he
  omega

/-- Exact rational form of a single doubly rooted term. Both divisions
are exact before casting. -/
theorem rational_term (N t : ℕ) (h : 3 ≤ N) (ht : 0 < t) (hle : t ≤ N) :
    (term F N t : ℚ) =
      (N:ℚ)^2 / (t:ℚ)^2 * ∑ s ∈ range (t+1), if Odd s then
        (t.choose s : ℚ) * ((t.factorial : ℚ) / s.factorial) * F s *
          ((PowerSeries.coeff N (U^s * V^(t-s)) : ℤ) : ℚ) else 0 := by
  let : NeZero N := ⟨by omega⟩
  have ht' : (t:ℚ)^2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr ht.ne')
  rw [exact_div N t h ht hle, div_mul_eq_mul_div]
  apply (eq_div_iff ht').mpr
  rw [mul_comm, ← Nat.cast_pow, ← Nat.cast_mul, marked_blocks N t h ht hle,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_sum]
  apply congrArg ((N:ℚ)^2 * ·)
  refine sum_congr rfl fun s hs => ?_
  have le : s ≤ t := Nat.le_of_lt_succ (mem_range.mp hs)
  rw [coefficient N t s ht le]
  split
  · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_div (Nat.factorial_dvd_factorial le)
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), Int.cast_natCast]
  · exact Nat.cast_zero

/-- The displayed power-series recurrence, indexed by t = j + 1 to
exclude the case where every edge is marked. -/
theorem cycliccount (N : ℕ) (h : 3 ≤ N) (ho : Odd N) :
    (2:ℚ) * N = ∑ j ∈ range N, let t := j + 1
      (-1:ℚ)^(N-t) * ((N:ℚ)^2 / (t:ℚ)^2 * ∑ s ∈ range (t+1), if Odd s then
        (t.choose s : ℚ) * ((t.factorial : ℚ) / s.factorial) * F s *
          ((PowerSeries.coeff N (U^s * V^(t-s)) : ℤ) : ℚ) else 0) := by
  have he := congrArg (Int.cast (R := ℚ)) (recurrence N h ho)
  simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_sum,
    Int.cast_pow, Int.cast_neg, Int.cast_one] at he
  refine he.trans (sum_congr rfl fun j hj => ?_)
  dsimp only
  rw [rational_term N (j+1) h (Nat.succ_pos _) (mem_range.mp hj)]

end PetalRecurrence
