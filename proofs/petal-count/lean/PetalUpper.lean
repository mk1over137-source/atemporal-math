/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed the Lean proof.
-/
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# Counting the alternating stages of Theorem 26

A direct Pascal recurrence for ordered forests replaces formal power series
and Lagrange inversion. Stage weights, including orientations, are over the
natural numbers. The embedding of timed permutations into this count
is proved in the companion PetalStages module.
-/

namespace PetalUpper

open Finset

/-- Count ordered forests with p roots and n internal vertices. The first root
either is a leaf or is internal with d+1 ordered children. -/
def forest (d : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | p + 1, n + 1 => forest d p (n + 1) + forest d (p + d + 1) n
termination_by p n => (n, p)

/-- Ballot identity in additive form so every operation is exact in ℕ. -/
theorem forest_ballot (d p n : ℕ) :
    forest d p (n + 1) + d * ((d + 1) * n + d + p).choose n =
      ((d + 1) * n + d + p).choose (n + 1) := by
  induction n generalizing p with
  | zero =>
    induction p with
    | zero => simp [forest]
    | succ p ih =>
      simp only [forest, Nat.mul_zero, Nat.zero_add, Nat.choose_zero_right, Nat.mul_one,
        Nat.choose_one_right] at ih ⊢
      omega
  | succ n hn =>
    induction p with
    | zero =>
      rw [forest, zero_add, add_zero]
      apply Nat.mul_right_cancel (Nat.succ_pos (n + 1))
      rw [Nat.choose_succ_right_eq]
      rw [show (d + 1) * (n + 1) + d - (n + 1) = d * (n + 1 + 1) by
        rw [add_mul, one_mul, mul_add d (n+1), mul_one]
        omega]
      rw [Nat.succ_eq_add_one]
      ring
    | succ p hp =>
      let m := (d + 1) * (n + 1) + d + p
      have hi := hn (p + d + 1)
      rw [show (d + 1) * n + d + (p + d + 1) = m by dsimp [m]; ring] at hi
      rw [forest, ← Nat.add_assoc _ p 1, Nat.choose_succ_succ', Nat.choose_succ_succ',
        Nat.mul_add]
      change forest d p (n + 1 + 1) + forest d (p + d + 1) (n + 1) +
        (d * m.choose n + d * m.choose (n + 1)) = m.choose (n + 1) + m.choose (n + 1 + 1)
      unfold m at hi ⊢
      omega

/-- The one-root coefficient, including the ternary coefficient in the upper bound. -/
theorem forest_one (d n : ℕ) :
    (d * n + 1) * forest d 1 n = ((d + 1) * n).choose n := by
  cases n with
  | zero => simp [forest]
  | succ n =>
    let m := (d + 1) * (n + 1)
    have h := forest_ballot d 1 n
    rw [show (d + 1) * n + d + 1 = m by dsimp [m]; ring] at h
    have eq := Nat.choose_succ_right_eq m n
    rw [show m - n = d * (n + 1) + 1 by dsimp [m]; rw [add_mul, one_mul]; omega] at eq
    change (d * (n+1) + 1) * forest d 1 (n+1) = m.choose (n+1)
    apply Nat.add_right_cancel (m := d * (m.choose (n+1) * (n+1)))
    calc
      _ = (d * (n+1) + 1) * (forest d 1 (n+1) + d * m.choose n) := by rw [eq]; ring
      _ = _ := by rw [h]; ring

theorem binary_one (n : ℕ) : forest 1 1 n = catalan n := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
  simpa [Nat.centralBinom, succ_mul_catalan_eq_centralBinom] using forest_one 1 n

/-- Evaluate a forest stage followed by a forest of possibly larger arity.
The shift q=0 gives ordinary convolution. For q=1 it increases binary
arity to ternary and passes the new stage size to the next stage. -/
theorem forest_sum (d q p r n : ℕ) :
    ∑ k ∈ range (n + 1), forest d p k * forest (d + q) (r + q*k) (n-k) =
      forest (d + q) (p + r) n := by
  induction n generalizing p r with
  | zero => simp [forest]
  | succ n hn =>
    induction p with
    | zero =>
      rw [sum_range_succ']
      simp [forest]
    | succ p hp =>
      have h := hp
      rw [sum_range_succ'] at h ⊢
      simp only [forest, add_mul, sum_add_distrib, Nat.add_sub_add_right] at h ⊢
      have g := hn (p + d + 1) (r + q)
      rw [show p + d + 1 + (r + q) = p + r + (d + q) + 1 by omega] at g
      simp only [Nat.mul_succ, add_comm (_ * _) q, ← add_assoc] at h ⊢
      rw [show p.succ + r = p+r+1 by omega, forest]
      omega

/-- The Catalan coefficients $[z^n]C(z)^{p+1}$ by ordinary convolution. -/
theorem binary_convolution (p n : ℕ) :
    forest 1 (p + 1) n =
      ∑ k ∈ range (n + 1), catalan k * forest 1 p (n-k) := by
  simpa [binary_one, add_comm 1 p] using (forest_sum 1 0 1 p n).symm

/-- The ternary tree coefficient at positive size is exactly the sum over
all choices of the first stage size followed by the smaller tail. -/
theorem alternating_stages (p n : ℕ) :
    ∑ i ∈ range (n + 1), forest 1 p (i + 1) * forest 2 (i + 1) (n-i) =
      forest 2 p (n + 1) := by
  have h := forest_sum 1 1 p 0 (n + 1)
  rw [sum_range_succ'] at h
  simpa [Nat.add_sub_add_right, forest] using h

/-- The number of ways to distribute, pair and orient k new blocks in the
order in which their endpoints are consecutive. -/
def stageCost (m k : ℕ) : ℕ :=
  2^k * (k.factorial * (2*m+k).choose k)

theorem stageCost_le (m k : ℕ) :
    m.factorial * stageCost m k ≤ 4^k * (m+k).factorial := by
  unfold stageCost
  rw [← Nat.ascFactorial_eq_factorial_mul_choose]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.ascFactorial_succ, pow_succ, pow_succ, ← Nat.add_assoc, Nat.factorial_succ]
    calc
      _ = (2 * (2*m+1+k)) * (m.factorial * (2^k * (2*m+1).ascFactorial k)) := by ring
      _ ≤ (4 * (m+k+1)) * (4^k * (m+k).factorial) :=
        Nat.mul_le_mul (by omega) ih
      _ = _ := by ring

/-- Weighted count over all compositions of n. Start at m already inserted
pairs and p available containers, initially m=0 and p=1. -/
def stageCount (m p : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => ∑ i ∈ range (n + 1), forest 1 p (i+1) * stageCost m (i+1) *
      stageCount (m + (i+1)) (i+1) (n-i)
termination_by n => n
decreasing_by omega

private theorem stageStep (m p k t : ℕ)
    (ih : (m+k).factorial * stageCount (m+k) k t ≤
      4^t * (m+k+t).factorial * forest 2 k t) :
    m.factorial * (forest 1 p k * stageCost m k * stageCount (m+k) k t) ≤
      4^(k+t) * (m+(k+t)).factorial * (forest 1 p k * forest 2 k t) := by
  calc
    _ = (m.factorial * stageCost m k) * (forest 1 p k * stageCount (m+k) k t) := by ring
    _ ≤ (4^k * (m+k).factorial) * (forest 1 p k * stageCount (m+k) k t) :=
      Nat.mul_le_mul_right _ (stageCost_le m k)
    _ = (4^k * forest 1 p k) * ((m+k).factorial * stageCount (m+k) k t) := by ring
    _ ≤ (4^k * forest 1 p k) * (4^t * (m+k+t).factorial * forest 2 k t) :=
      Nat.mul_le_mul_left _ ih
    _ = _ := by rw [pow_add, ← Nat.add_assoc]; ring

theorem stageCount_le (m p n : ℕ) :
    m.factorial * stageCount m p n ≤ 4^n * (m+n).factorial * forest 2 p n := by
  induction n using Nat.strong_induction_on generalizing m p with
  | ind n ih =>
    cases n with
    | zero => simp [stageCount, forest]
    | succ n =>
      rw [stageCount, ← alternating_stages, mul_sum, mul_sum]
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_range.mp hi
      have h := stageStep m p (i+1) (n-i) (ih (n-i) (by omega) (m+(i+1)) (i+1))
      rwa [show i+1+(n-i) = n+1 by omega] at h

/-- Explicit ternary bound for stage encodings of n pairs. -/
theorem stageCount_upper (n : ℕ) :
    (2*n+1) * stageCount 0 1 n ≤ 4^n * n.factorial * (3*n).choose n := by
  have h := stageCount_le 0 1 n
  rw [Nat.factorial_zero, one_mul, zero_add] at h
  refine (Nat.mul_le_mul_left _ h).trans_eq ?_
  rw [← mul_assoc, mul_comm (2*n+1), mul_assoc, forest_one]

/-- Reduce a finite upper estimate to the encoding of a cyclic permutation
by its last survivor in two orders and a linear stage encoding. -/
theorem finite_upper (n F : ℕ) (h : F ≤ (2*n+1)^2 * stageCount 0 1 n) :
    F ≤ (2*n+1) * 4^n * n.factorial * (3*n).choose n := by
  apply h.trans
  rw [sq, mul_assoc, mul_assoc (2*n+1) (4^n), mul_assoc]
  exact Nat.mul_le_mul_left _ (stageCount_upper n)

/-- One term of the binomial expansion of 3^(3n). -/
theorem base_bound (n : ℕ) : 4^n * (3*n).choose n ≤ 27^n := by
  have h : 1^n * 2^(3*n-n) * (3*n).choose n ≤
      ∑ k ∈ range (3*n+1), 1^k * 2^(3*n-k) * (3*n).choose k :=
    single_le_sum (f := fun k => 1^k * 2^(3*n-k) * (3*n).choose k)
      (fun _ _ => Nat.zero_le _) (show n ∈ range (3*n+1) by simp; omega)
  have he := add_pow (1 : ℕ) 2 (3*n)
  simp only [Nat.cast_id] at he
  rw [← he, one_pow, one_mul, show 3*n-n = 2*n by omega, pow_mul, pow_mul] at h
  exact h

end PetalUpper
