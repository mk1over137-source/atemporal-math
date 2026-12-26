/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this part of the Lean proof for the petal count manuscript.
-/
import PetalUpper
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# The stage sum satisfies the layer recurrence

The stage sum `stageCount 0 1 n` is split into numbers `A n d` that satisfy the recurrence
of the layers. The proof uses finite sums only. It mentions neither words nor matchings.
-/

namespace StretchAlt

open Finset PetalUpper

/-- An alternating sum of forest numbers. It is the coefficient of z^n in the identity
Cat(-z/(1-z)^2) = 1-z raised to the power p and multiplied by (1-z)^(-c-1). -/
theorem forest_alternating (p c n : ℕ) (h : p ≤ c + 1) :
    ∑ k ∈ range (n + 1), (-1 : ℤ)^k * (forest 1 p k * (c + n + k).choose (n - k) : ℕ) =
      ((c + 1 - p).multichoose n : ℕ) := by
  induction n generalizing p c with
  | zero => simp [forest]
  | succ n hn =>
    induction p with
    | zero =>
      rw [sum_range_succ']
      simp [forest, Nat.multichoose_eq, show c + 1 + (n + 1) - 1 = c + (n + 1) by omega]
    | succ p hp =>
      have h₁ := hp (by omega)
      have h₂ := hn (p + 2) (c + 2) (by omega)
      have hm := Nat.multichoose_succ_succ (c - p) n
      rw [show c - p + 1 = c + 1 - p by omega] at hm
      rw [show c + 2 + 1 - (p + 2) = c + 1 - p by omega] at h₂
      rw [show c + 1 - (p + 1) = c - p by omega]
      rw [sum_range_succ'] at h₁ ⊢
      have key : ∑ k ∈ range (n + 1), (-1 : ℤ)^(k+1) *
            (forest 1 (p+1) (k+1) * (c + (n+1) + (k+1)).choose (n + 1 - (k+1)) : ℕ) =
          ∑ k ∈ range (n + 1), (-1 : ℤ)^(k+1) *
            (forest 1 p (k+1) * (c + (n+1) + (k+1)).choose (n + 1 - (k+1)) : ℕ) -
          ∑ k ∈ range (n + 1), (-1 : ℤ)^k *
            (forest 1 (p+2) k * (c + 2 + n + k).choose (n - k) : ℕ) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun k _ => ?_
        rw [forest, show c + (n+1) + (k+1) = c + 2 + n + k by ring,
          show n + 1 - (k + 1) = n - k by omega]
        push_cast
        ring
      rw [key, h₂]
      simp only [forest] at h₁ ⊢
      rw [hm] at h₁
      push_cast at h₁ ⊢
      linarith

/-- Signed recurrence of the general stage sum with m placed pairs and p containers. -/
theorem stage_signed (n m p : ℕ) (h : p ≤ 2*m + 1) :
    ∑ j ∈ range (n + 1), (-1 : ℤ)^j *
        (2^j * j.factorial * (2*(m + n) - j).choose j ^ 2 * stageCount m p (n - j) : ℕ) =
      (-1)^n * (2^n * n.factorial * (2*m + 1 - p).multichoose n * (2*m + n).choose n : ℕ) := by
  induction n using Nat.strong_induction_on generalizing m p with
  | ind n ih =>
    -- expand the stage recurrence in every term except the last one
    have expand : ∀ j ∈ range n, stageCount m p (n - j) =
        ∑ k ∈ range (n - j), forest 1 p (k+1) * stageCost m (k+1) *
          stageCount (m + (k+1)) (k+1) (n - (k+1) - j) := by
      intro j hj
      rw [mem_range] at hj
      obtain ⟨t, ht⟩ : ∃ t, n - j = t + 1 := ⟨n - j - 1, by omega⟩
      rw [ht, stageCount]
      refine sum_congr rfl fun k _ => ?_
      rw [show n - (k+1) - j = t - k by omega]
    let g (j k : ℕ) : ℤ := (forest 1 p (k+1) * stageCost m (k+1) : ℕ) * ((-1 : ℤ)^j *
      (2^j * j.factorial * (2*(m + (k+1) + (n - (k+1))) - j).choose j ^ 2 *
        stageCount (m + (k+1)) (k+1) (n - (k+1) - j) : ℕ))
    have split : ∑ j ∈ range n, (-1 : ℤ)^j *
        (2^j * j.factorial * (2*(m + n) - j).choose j ^ 2 * stageCount m p (n - j) : ℕ) =
        ∑ k ∈ range n, ∑ j ∈ range (n - (k+1) + 1), g j k := by
      calc
        _ = ∑ j ∈ range n, ∑ k ∈ range (n - j), g j k := by
          refine sum_congr rfl fun j hj => ?_
          rw [expand j hj]
          push_cast
          simp only [mul_sum]
          refine sum_congr rfl fun k hk => ?_
          rw [mem_range] at hj hk
          simp only [g]
          rw [show m + (k+1) + (n - (k+1)) = m + n by omega]
          push_cast
          ring
        _ = _ := by
          refine sum_comm' ?_
          intro j k
          simp only [mem_range]
          omega
    have inner : ∀ k ∈ range n, ∑ j ∈ range (n - (k+1) + 1), g j k =
        (-1 : ℤ)^n * (2^n * n.factorial * (2*m + n).choose n : ℕ) *
          ((-1 : ℤ)^(k+1) * (forest 1 p (k+1) * (2*m + n + (k+1)).choose (n - (k+1)) : ℕ)) := by
      intro k hk
      rw [mem_range] at hk
      simp only [g]
      rw [← mul_sum, ih (n - (k+1)) (by omega) (m + (k+1)) (k+1) (by omega)]
      obtain ⟨t, rfl⟩ : ∃ t, n = k + 1 + t := ⟨n - (k+1), by omega⟩
      rw [Nat.add_sub_cancel_left, Nat.multichoose_eq,
        show 2 * (m + (k+1)) + 1 - (k+1) + t - 1 = 2*m + (k + 1 + t) by omega,
        show 2 * (m + (k+1)) + t = 2*m + (k+1+t) + (k+1) by omega]
      have hf : (k+1).factorial * (2*m + (k+1)).choose (k+1) *
          (t.factorial * (2*m + (k+1+t)).choose t) =
          (k+1+t).factorial * (2*m + (k+1+t)).choose (k+1+t) := by
        apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (2*m))
        have h₁ := Nat.add_choose_mul_factorial_mul_factorial (2*m) (k+1)
        have h₂ := Nat.add_choose_mul_factorial_mul_factorial (2*m+(k+1)) t
        have h₃ := Nat.add_choose_mul_factorial_mul_factorial (2*m) (k+1+t)
        rw [show 2*m + (k+1) + t = 2*m + (k+1+t) by omega] at h₂
        calc
          _ = (2*m + (k+1+t)).choose t * ((2*m + (k+1)).choose (k+1) * (2*m).factorial *
            (k+1).factorial) * t.factorial := by ring
          _ = _ := by rw [h₁, h₂, ← h₃]; ring
      have hz := congrArg (Nat.cast (R := ℤ)) hf
      unfold stageCost
      push_cast at hz ⊢
      have hs : (-1 : ℤ)^t = (-1)^(k+1+t) * (-1)^(k+1) := by
        rw [pow_add]
        have : (-1 : ℤ)^(k+1) * (-1)^(k+1) = 1 := by rw [← mul_pow]; simp
        calc (-1 : ℤ)^t = ((-1)^(k+1) * (-1)^(k+1)) * (-1)^t := by rw [this, one_mul]
          _ = _ := by ring
      rw [hs, pow_add (2 : ℤ) (k+1) t]
      linear_combination ((-1 : ℤ)^(k+1+t) * (-1)^(k+1) * 2^(k+1) * 2^t * forest 1 p (k+1) *
        (2*m + (k+1+t) + (k+1)).choose t) * hz
    rw [sum_range_succ, split, sum_congr rfl inner, ← mul_sum]
    have h₀ := forest_alternating p (2*m) n h
    rw [sum_range_succ'] at h₀
    generalize ∑ k ∈ range n, (-1 : ℤ)^(k+1) *
      (forest 1 p (k+1) * (2*m + n + (k+1)).choose (n - (k+1)) : ℕ) = T at h₀ ⊢
    rw [Nat.sub_self, show 2*(m+n) - n = 2*m + n by omega]
    simp only [forest, stageCount, Nat.add_zero, Nat.sub_zero, pow_zero, one_mul] at h₀ ⊢
    push_cast
    linear_combination (-1 : ℤ)^n * (2^n * n.factorial * (2*m + n).choose n) * h₀

/-- The signed recurrence of the stage sum. It determines all values from the value 1 at n = 0. -/
theorem stage_recurrence (n : ℕ) (hn : 0 < n) :
    ∑ j ∈ range (n + 1), (-1 : ℤ)^j *
      (2^j * j.factorial * (2*n - j).choose j ^ 2 * stageCount 0 1 (n - j) : ℕ) = 0 := by
  have h := stage_signed n 0 1 (by omega)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  simpa using h

/-- Number of admissible choices of d gaps in each of two orders with m gaps when k pairs of
gaps are blocked, defined by successive differences. -/
def D (m d : ℕ) : ℕ → ℤ
  | 0 => (m.multichoose d : ℤ)^2
  | k + 1 => D m d k - D (m - 1) d k

/-- The part of the stage sum with d exposed pairs, written with the signed recurrence. -/
def A (n d : ℕ) : ℤ :=
  2^d * d.factorial * ∑ i ∈ range (n - d + 1), (-1 : ℤ)^i *
    (2^i * i.factorial * (2*(n - d) - i).choose i ^ 2 * (2*(n - d) - i + d).choose d ^ 2 *
      stageCount 0 1 (n - d - i) : ℕ)

theorem A_zero (n : ℕ) : A n 0 = if n = 0 then 1 else 0 := by
  have h := stage_signed n 0 1 (by omega)
  simp only [Nat.zero_add, Nat.mul_zero, Nat.sub_self] at h
  simp only [A, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.sub_zero,
    Nat.choose_zero_right, one_pow, Nat.mul_one]
  rw [h]
  cases n <;> simp

theorem D_eq (m d k : ℕ) :
    D m d k = ∑ i ∈ range (k + 1), (-1 : ℤ)^i * k.choose i * ((m - i).multichoose d : ℤ)^2 := by
  induction k generalizing m with
  | zero => simp [D]
  | succ k ih =>
    rw [D, ih, ih, sum_range_succ' _ (k+1), sum_range_succ' _ k]
    have h := sum_range_succ (fun i => (-1 : ℤ)^(i+1) * (k.choose (i+1)) *
      ((m - (i+1)).multichoose d : ℤ)^2) k
    simp only [Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul, add_zero] at h
    rw [← h, add_sub_right_comm, ← sum_sub_distrib]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      rw [Nat.choose_succ_succ', show m - 1 - i = m - (i+1) by omega]
      push_cast
      ring
    · simp

/-- Orthogonality of binomial coefficients. -/
theorem choose_orthogonal (t i : ℕ) :
    ∑ d ∈ range (t + 1), (-1 : ℤ)^(t-d) * (t.choose d * d.choose i) = if t = i then 1 else 0 := by
  rcases lt_or_ge t i with h | h
  · rw [ite_eq_right h.ne]
    refine sum_eq_zero fun d hd => ?_
    rw [Nat.choose_eq_zero_of_lt (show d < i by rw [mem_range] at hd; omega)]
    simp
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_assoc, sum_range_add, sum_eq_zero, zero_add]
    · have e : ∀ v ∈ range (u+1), (-1 : ℤ)^(i+u-(i+v)) * ((i+u).choose (i+v) * (i+v).choose i) =
          (i+u).choose i * (-1)^u * ((-1)^v * u.choose v) := by
        intro v hv
        obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ (mem_range.mp hv))
        have hc := Nat.choose_mul (n := i+(v+w)) (k := i+v) (s := i) (by omega)
        rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at hc
        have hz := congrArg (Nat.cast (R := ℤ)) hc
        push_cast at hz
        rw [show i + (v+w) - (i+v) = w by omega, hz]
        have hs : (-1 : ℤ)^v * (-1)^v = 1 := by rw [← mul_pow]; simp
        rw [pow_add]
        linear_combination -(((i+(v+w)).choose i : ℤ) * (v+w).choose v * (-1)^w) * hs
      rw [sum_congr rfl e, ← mul_sum, Int.alternating_sum_range_choose]
      by_cases hu : u = 0
      · subst u; simp
      · simp [hu]
    · intro d hd
      rw [Nat.choose_eq_zero_of_lt (mem_range.mp hd)]
      simp

/-- Binomial moments of the numbers A n d. -/
theorem A_moment (n i : ℕ) (h : i ≤ n) :
    ∑ d ∈ range (n + 1), (d.choose i : ℤ) * A n d =
      (2^i * i.factorial * (2*n - i).choose i ^ 2 * stageCount 0 1 (n - i) : ℕ) := by
  let g (d j : ℕ) : ℤ := (d.choose i : ℤ) * (2^d * d.factorial * ((-1)^j *
    (2^j * j.factorial * (2*(n - d) - j).choose j ^ 2 * (2*(n - d) - j + d).choose d ^ 2 *
      stageCount 0 1 (n - d - j) : ℕ)))
  let c (t : ℕ) : ℤ := (2^t * t.factorial * (2*n - t).choose t ^ 2 * stageCount 0 1 (n - t) : ℕ)
  have inner : ∀ t ∈ range (n+1), ∑ d ∈ range (t+1), g d (t-d) = if t = i then c t else 0 := by
    intro t ht
    rw [mem_range] at ht
    have e : ∀ d ∈ range (t+1), g d (t-d) =
        c t * ((-1)^(t-d) * (t.choose d * d.choose i)) := by
      intro d hd
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ (mem_range.mp hd))
      simp only [g, c]
      rw [Nat.add_sub_cancel_left, show n - d - j = n - (d+j) by omega,
        show 2*(n-d) - j + d = 2*n - (d+j) by omega,
        show 2*(n-d) - j = 2*n - (d+j) - d by omega]
      have h₁ := Nat.choose_mul (n := 2*n-(d+j)) (k := d+j) (s := d) (by omega)
      have h₂ := Nat.add_choose_mul_factorial_mul_factorial d j
      rw [Nat.add_sub_cancel_left] at h₁
      rw [← Nat.choose_symm_add] at h₂
      have z₁ := congrArg (Nat.cast (R := ℤ)) h₁
      have z₂ := congrArg (Nat.cast (R := ℤ)) h₂
      push_cast at z₁ z₂ ⊢
      rw [← z₂, pow_add (2:ℤ)]
      linear_combination -(d.choose i : ℤ) * 2^d * 2^j * d.factorial * j.factorial * (-1)^j *
        stageCount 0 1 (n - (d+j)) * (((2*n-(d+j)).choose (d+j) : ℤ) * (d+j).choose d +
          (2*n-(d+j)).choose d * (2*n-(d+j)-d).choose j) * z₁
    rw [sum_congr rfl e, ← mul_sum, choose_orthogonal, mul_ite, mul_one, mul_zero]
  calc
    _ = ∑ d ∈ range (n+1), ∑ j ∈ range (n+1-d), g d j := by
      refine sum_congr rfl fun d hd => ?_
      rw [mem_range] at hd
      rw [show n + 1 - d = n - d + 1 by omega, A, mul_sum, mul_sum]
    _ = _ := by
      rw [← sum_range_diag_flip, sum_congr rfl inner, sum_ite_eq', ite_eq_left (by simpa using h)]

/-- The numbers A n d split the stage sum. -/
theorem A_sum (n : ℕ) : ∑ d ∈ range (n + 1), A n d = stageCount 0 1 n := by
  simpa using A_moment n 0 (Nat.zero_le _)

/-- The layer recurrence. -/
theorem A_layer (r d : ℕ) :
    A (r + d) d = 2^d * d.factorial * ∑ k ∈ range (r + 1), A r k * D (2*r + 1) d k := by
  rw [A, Nat.add_sub_cancel]
  congr 1
  have h : ∀ k ∈ range (r+1), A r k * D (2*r+1) d k = ∑ i ∈ range (r+1),
      (-1 : ℤ)^i * ((2*r+1-i).multichoose d : ℤ)^2 * ((k.choose i : ℤ) * A r k) := by
    intro k hk
    rw [D_eq, mul_sum]
    refine sum_subset_zero_on_sdiff (range_subset_range.mpr (mem_range.mp hk)) (fun i hi => ?_)
      (fun i _ => by ring)
    rw [mem_sdiff, mem_range, mem_range] at hi
    rw [Nat.choose_eq_zero_of_lt (show k < i by omega)]
    simp
  rw [sum_congr rfl h, sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [← mul_sum, A_moment r i hi', Nat.multichoose_eq, show 2*r+1-i+d-1 = 2*r-i+d by omega]
  push_cast
  ring

end StretchAlt
