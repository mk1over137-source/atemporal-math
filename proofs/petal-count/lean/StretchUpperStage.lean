/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this part of the Lean proof for the petal count manuscript.
-/
import PetalUpper
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Weighted stage sums: tools for the stretched exponential upper bound

`PetalUpper.stageCount 0 1 n` is the stage sum over all compositions of `n`. This file has the
three finite tools that turn a bound for one stage into a bound for the whole sum.

* `stageCost_le_exp`: the cost of one stage with the Gaussian gain that the bound
  `PetalUpper.stageCost_le` throws away.
* `forest_potential_sum`: the ballot numbers `forest 1 p k` summed against the potential
  `A - D θ^k`. It is an inequality for finite sums and is proved by induction from the recurrence
  of `forest`.
* `stageCount_le_of_super`: every supersolution of the one-stage inequality bounds the stage sum.
-/

namespace StretchUpper

open Finset PetalUpper

/-- One stage of `k` new pairs after `m` old pairs: for every real number `N ≥ m + k` that is
positive, `m! * stageCost m k ≤ 4^k * (m+k)! * exp (-k(k+1)/(4N))`. -/
theorem stageCost_le_exp (m k : ℕ) (N : ℝ) (hN : 0 < N) (h : (m : ℝ) + k ≤ N) :
    (m.factorial : ℝ) * stageCost m k ≤
      4^k * (m+k).factorial * Real.exp (-((k:ℝ) * (k+1) / (4*N))) := by
  have key : (m.factorial : ℝ) * (2^k * ((2*m+1).ascFactorial k : ℕ)) ≤
      4^k * (m+k).factorial * Real.exp (-((k:ℝ) * (k+1) / (4*N))) := by
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast at h
      have ih := ih (by linarith)
      have hs : (2 : ℝ) * (2*m+1+k) ≤ 4 * (m+k+1) * Real.exp (-(((k:ℝ)+1) / (2*N))) := by
        have h₁ : 1 - ((k:ℝ)+1) / (2*N) ≤ Real.exp (-(((k:ℝ)+1) / (2*N))) := by
          have := Real.add_one_le_exp (-(((k:ℝ)+1) / (2*N)))
          linarith
        have h₂ : ((k:ℝ)+1) / (2*N) * (4 * (m+k+1)) ≤ 2 * (k+1) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          have : ((k:ℝ)+1) * (m+k+1) ≤ (k+1) * N := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
          nlinarith
        have h₃ := mul_le_mul_of_nonneg_left h₁ (show (0:ℝ) ≤ 4 * (m+k+1) by positivity)
        linarith
      have he : Real.exp (-(((k+1 : ℕ):ℝ) * ((k+1 : ℕ)+1) / (4*N))) =
          Real.exp (-((k:ℝ) * (k+1) / (4*N))) * Real.exp (-(((k:ℝ)+1) / (2*N))) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        field_simp
        ring
      rw [he, Nat.ascFactorial_succ, ← Nat.add_assoc m k 1, Nat.factorial_succ]
      push_cast
      calc
        _ = (2 * (2*(m:ℝ)+1+k)) * (m.factorial * (2^k * ((2*m+1).ascFactorial k : ℕ))) := by
          ring
        _ ≤ (4 * (m+k+1) * Real.exp (-(((k:ℝ)+1) / (2*N)))) *
            (4^k * (m+k).factorial * Real.exp (-((k:ℝ) * (k+1) / (4*N)))) :=
          mul_le_mul hs ih (by positivity) (by positivity)
        _ = _ := by ring
  have hc : stageCost m k = 2^k * (2*m+1).ascFactorial k := by
    rw [stageCost, Nat.ascFactorial_eq_factorial_mul_choose]
  rw [hc]
  push_cast
  exact key

/-- The ballot numbers against the potential `A - D θ^k`, as an inequality for every finite
partial sum. The numbers `θ = (1-2e)(1+e)` and `1/(1+e)` are a rational parametrisation of the
curve on which `(2/3) Cat(2θ/9) = 1/(1+e)`, where `Cat` is the generating function of the Catalan
numbers. -/
theorem forest_potential_sum {e A : ℝ} (he : 0 ≤ e) (he2 : 2*e ≤ 1) (K p : ℕ) (D : ℝ)
    (hD : 0 ≤ D) (hA : D ≤ A) :
    ∑ k ∈ range (K+1), (forest 1 p k : ℝ) * (2/9)^k * (A - D * ((1-2*e)*(1+e))^k) ≤
      (3/2)^p * (A - D * ((1+e)⁻¹)^p) := by
  have hu0 : 0 ≤ (1+e)⁻¹ := by positivity
  have hu1 : (1+e)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hθ0 : 0 ≤ (1-2*e)*(1+e) := mul_nonneg (by linarith) (by linarith)
  have hθ1 : (1-2*e)*(1+e) ≤ 1 := by nlinarith
  have hbase (p : ℕ) (D : ℝ) (hD : 0 ≤ D) (hA : D ≤ A) :
      A - D ≤ (3/2)^p * (A - D * ((1+e)⁻¹)^p) := by
    have h₁ : D * ((1+e)⁻¹)^p ≤ D := mul_le_of_le_one_right hD (pow_le_one₀ hu0 hu1)
    have h₂ : (1:ℝ) ≤ (3/2)^p := one_le_pow₀ (by norm_num)
    nlinarith
  induction K generalizing p D with
  | zero => simpa [forest] using hbase p D hD hA
  | succ K ihK =>
    induction p with
    | zero =>
      rw [sum_range_succ']
      simp [forest]
    | succ p ihp =>
      have hK := ihK (p+2) (D * ((1-2*e)*(1+e))) (mul_nonneg hD hθ0)
        ((mul_le_of_le_one_right hD hθ1).trans hA)
      rw [sum_range_succ'] at ihp ⊢
      have hsplit : ∑ k ∈ range (K+1), (forest 1 (p+1) (k+1) : ℝ) * (2/9)^(k+1) *
          (A - D * ((1-2*e)*(1+e))^(k+1)) =
          ∑ k ∈ range (K+1), (forest 1 p (k+1) : ℝ) * (2/9)^(k+1) *
            (A - D * ((1-2*e)*(1+e))^(k+1)) +
          2/9 * ∑ k ∈ range (K+1), (forest 1 (p+2) k : ℝ) * (2/9)^k *
            (A - D * ((1-2*e)*(1+e)) * ((1-2*e)*(1+e))^k) := by
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun k _ => ?_
        rw [forest]
        push_cast
        ring
      rw [hsplit]
      have hz (q : ℕ) : forest 1 q 0 = 1 := by simp [forest]
      simp only [hz, Nat.cast_one, pow_zero, mul_one, one_mul] at ihp ⊢
      have hid : (3/2:ℝ)^p * (A - D * ((1+e)⁻¹)^p) +
          2/9 * ((3/2)^(p+2) * (A - D * ((1-2*e)*(1+e)) * ((1+e)⁻¹)^(p+2))) =
          (3/2)^(p+1) * (A - D * ((1+e)⁻¹)^(p+1)) := by
        have : (1:ℝ)+e ≠ 0 := by positivity
        rw [pow_add ((1+e)⁻¹) p 2, pow_succ ((1+e)⁻¹) p, pow_add (3/2:ℝ) p 2, pow_succ (3/2:ℝ) p]
        field_simp
        ring
      linarith

/-- A supersolution bounds the stage sum. Let `Ψ m p` be real numbers for `m` old pairs and a last
stage of size `p`. If `Ψ n p ≥ 1` for `p ≥ 1` and if for all `m < n` and `p ≥ 1` the one-stage sum
over the next stage size `k = i+1 ≤ n-m`, with weight `forest 1 p k * (4/27)^k` and gain
`exp (-k(k+1)/(4(m+k)))`, is at most `Ψ m p`, then
`m! * stageCount m p t ≤ 27^t * n! * Ψ m p` whenever `m + t = n` and `p ≥ 1`. -/
theorem stageCount_le_of_super (n : ℕ) (Ψ : ℕ → ℕ → ℝ)
    (hend : ∀ p, 1 ≤ p → 1 ≤ Ψ n p)
    (hstep : ∀ m p, m < n → 1 ≤ p →
      ∑ i ∈ range (n-m), (forest 1 p (i+1) : ℝ) * (4/27)^(i+1) *
        Real.exp (-(((i:ℝ)+1) * (i+2) / (4*((m:ℝ)+i+1)))) * Ψ (m+(i+1)) (i+1) ≤ Ψ m p)
    (t m p : ℕ) (hm : m + t = n) (hp : 1 ≤ p) :
    (m.factorial : ℝ) * stageCount m p t ≤ 27^t * n.factorial * Ψ m p := by
  induction t using Nat.strong_induction_on generalizing m p with
  | _ t ih =>
    cases t with
    | zero =>
      obtain rfl : m = n := by omega
      simpa [stageCount] using
        le_mul_of_one_le_right (show (0:ℝ) ≤ m.factorial by positivity) (hend p hp)
    | succ t =>
      have hs := hstep m p (by omega) hp
      rw [show n - m = t+1 by omega] at hs
      rw [stageCount]
      push_cast
      rw [mul_sum]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hs
        (show (0:ℝ) ≤ 27^(t+1) * n.factorial by positivity))
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_range.mp hi
      have h₁ := ih (t-i) (by omega) (m+(i+1)) (i+1) (by omega) (by omega)
      have h₂ := stageCost_le_exp m (i+1) ((m:ℝ)+i+1) (by positivity) (by push_cast; linarith)
      push_cast at h₂
      rw [show ((i:ℝ)+1+1) = i+2 by ring] at h₂
      have h27 : (27:ℝ)^(t+1) = 27^(t-i) * 27^(i+1) := by rw [← pow_add]; congr 1; omega
      have h4 : (4:ℝ)^(i+1) = 27^(i+1) * (4/27)^(i+1) := by rw [← mul_pow]; norm_num
      calc
        _ = ((m.factorial:ℝ) * stageCost m (i+1)) *
            (forest 1 p (i+1) * stageCount (m+(i+1)) (i+1) (t-i)) := by ring
        _ ≤ (4^(i+1) * (m+(i+1)).factorial *
              Real.exp (-(((i:ℝ)+1) * (i+2) / (4*((m:ℝ)+i+1))))) *
            (forest 1 p (i+1) * stageCount (m+(i+1)) (i+1) (t-i)) :=
          mul_le_mul_of_nonneg_right h₂ (by positivity)
        _ = 4^(i+1) * Real.exp (-(((i:ℝ)+1) * (i+2) / (4*((m:ℝ)+i+1)))) * forest 1 p (i+1) *
            ((m+(i+1)).factorial * stageCount (m+(i+1)) (i+1) (t-i)) := by ring
        _ ≤ 4^(i+1) * Real.exp (-(((i:ℝ)+1) * (i+2) / (4*((m:ℝ)+i+1)))) * forest 1 p (i+1) *
            (27^(t-i) * n.factorial * Ψ (m+(i+1)) (i+1)) :=
          mul_le_mul_of_nonneg_left h₁ (by positivity)
        _ = _ := by rw [h27, h4]; ring

/-- The form of `stageCount_le_of_super` that is used below. The potential after `m` pairs
with `p` open slots is `(3/2)^p * (A - D (1+e m)⁻¹^p) * E m`. The hypothesis `h` compares the two
last factors for one stage of size `k`. -/
theorem stageCount_le_of_potential (n : ℕ) {A D : ℝ} (hD : 0 ≤ D) (hA : D + 1 ≤ A)
    (e E : ℕ → ℝ) (he : ∀ m, 0 ≤ e m) (he2 : ∀ m, 2 * e m ≤ 1) (hE : ∀ m, 0 ≤ E m)
    (hEn : 1 ≤ E n)
    (h : ∀ m k, 1 ≤ k → m + k ≤ n →
      Real.exp (-((k:ℝ) * (k+1) / (4*((m:ℝ)+k)))) * ((A - D * ((1 + e (m+k))⁻¹)^k) * E (m+k)) ≤
        (A - D * ((1 - 2 * e m) * (1 + e m))^k) * E m) :
    (stageCount 0 1 n : ℝ) ≤
      27^n * n.factorial * (3/2 * (A - D * (1 + e 0)⁻¹) * E 0) := by
  have hu (m p : ℕ) : D * ((1 + e m)⁻¹)^p ≤ D :=
    mul_le_of_le_one_right hD (pow_le_one₀ (inv_nonneg.mpr (by linarith [he m]))
      (inv_le_one_of_one_le₀ (by linarith [he m])))
  have key := stageCount_le_of_super n
    (fun m p => (3/2)^p * (A - D * ((1 + e m)⁻¹)^p) * E m) ?_ ?_ n 0 1 (by omega) le_rfl
  · simpa using key
  · intro p _
    have h₁ : (1:ℝ) ≤ (3/2)^p := one_le_pow₀ (by norm_num)
    have h₂ : 1 ≤ A - D * ((1 + e n)⁻¹)^p := by linarith [hu n p]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h₁ h₂) hEn
  · intro m p hm _
    have hs := forest_potential_sum (he m) (he2 m) (n-m) p D hD (by linarith : D ≤ A)
    rw [sum_range_succ'] at hs
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (hE m))
    rw [add_mul, sum_mul]
    refine le_trans (sum_le_sum fun i hi => ?_) (le_add_of_nonneg_right ?_)
    · have hi' := mem_range.mp hi
      have h₁ := h m (i+1) (by omega) (by omega)
      push_cast at h₁
      rw [show ((i:ℝ)+1+1) = i+2 by ring, show (m:ℝ)+(i+1) = m+i+1 by ring] at h₁
      have h₂ : (2/9:ℝ)^(i+1) = (4/27)^(i+1) * (3/2)^(i+1) := by rw [← mul_pow]; norm_num
      rw [h₂]
      refine (le_of_eq ?_).trans ((mul_le_mul_of_nonneg_left h₁
        (show (0:ℝ) ≤ forest 1 p (i+1) * (4/27)^(i+1) * (3/2)^(i+1) by positivity)).trans_eq ?_)
      · ring
      · ring
    · refine mul_nonneg (mul_nonneg (by positivity) ?_) (hE m)
      rw [pow_zero, mul_one]
      linarith

end StretchUpper
