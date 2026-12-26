/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this part of the Lean proof for the petal count manuscript.
-/
import PetalUpper
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring

/-!
# The stage sum, one ternary vertex at a time

The recursion of `PetalUpper.stageCount` chooses a whole stage at once. Here it is refined to
single decisions: an open slot of the previous stage is either closed, or it receives a new pair
and is replaced by two open slots. No probability is used. The numbers of slots and of pairs
in the current stage form a walk with the two steps `-1` and `+2`.
-/

namespace StretchLower

open Finset PetalUpper

/-- The weighted number of ways to finish an encoding if `m` pairs are in finished stages,
`j` pairs are already in the current stage, `p` slots of the previous stage are still open,
and `r` pairs remain to be inserted. The summation index is the number of further pairs of
the current stage. -/
def refined (m j p r : ℕ) : ℕ :=
  ∑ k ∈ range (r + 1), forest 1 p k * (2 ^ k * (2 * m + j + 1).ascFactorial k) *
    stageCount (m + j + k) (j + k) (r - k)

theorem forest_zero_right (d p : ℕ) : forest d p 0 = 1 := by
  cases p <;> simp [forest]

theorem stageCount_zero_right (m p : ℕ) : stageCount m p 0 = 1 := by
  simp [stageCount]

theorem stageCount_no_slot (m r : ℕ) : stageCount m 0 (r + 1) = 0 := by
  simp [stageCount, forest]

/-- No pair remains: there is exactly one way to finish. -/
theorem refined_zero (m j p : ℕ) : refined m j p 0 = 1 := by
  simp [refined, forest_zero_right, stageCount_zero_right]

/-- No slot is open: the current stage is finished and its `j` pairs are the next slots. -/
theorem refined_no_slot (m j r : ℕ) : refined m j 0 r = stageCount (m + j) j r := by
  unfold refined
  rw [sum_range_succ']
  simp [forest]

/-- At the beginning of a stage the refined count is the stage sum. -/
theorem refined_start (m p r : ℕ) : refined m 0 p r = stageCount m p r := by
  cases r with
  | zero => rw [refined_zero, stageCount_zero_right]
  | succ r =>
    unfold refined
    rw [sum_range_succ']
    simp only [add_zero, zero_add, Nat.sub_zero, stageCount_no_slot, mul_zero]
    rw [stageCount]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.add_sub_add_right, stageCost, ← Nat.ascFactorial_eq_factorial_mul_choose]

/-- The two decisions at an open slot: close it, or insert a pair, which has
`2 * (2 * m + j + 1)` positions and orientations and leaves two open slots. -/
theorem refined_step (m j p r : ℕ) :
    refined m j (p + 1) (r + 1) =
      refined m j p (r + 1) + 2 * (2 * m + j + 1) * refined m (j + 1) (p + 2) r := by
  unfold refined
  rw [sum_range_succ', sum_range_succ' _ (r + 1), mul_sum]
  simp only [forest_zero_right]
  refine Eq.trans ?_ (Nat.add_right_comm _ _ _)
  rw [← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  have h := Nat.succ_ascFactorial (2 * m + j + 1) k
  have h' := Nat.ascFactorial_succ (n := 2 * m + j + 1) (k := k)
  rw [← h, Nat.succ_eq_add_one] at h'
  rw [forest, h', Nat.add_sub_add_right,
    show m + (j + 1) + k = m + j + (k + 1) by omega, show j + 1 + k = j + (k + 1) by omega,
    show 2 * m + (j + 1) + 1 = 2 * m + j + 1 + 1 by omega]
  ring

end StretchLower
