/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Round

/-! # Combining adjacent-pair decay and decay at sixteen times the frequency -/

namespace Adjacency

private theorem near_integer {t : ℝ} (ht : |t - (round t : ℝ)| < 1/32) :
    |16*t - (round (16*t) : ℝ)| = 16 * |t - (round t : ℝ)| := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp ht
  have hr : round (16*t) = 16 * round t := by
    rw [round_eq_iff, Set.mem_Ico]
    push_cast
    constructor <;> linarith
  rw [hr, Int.cast_mul, Int.cast_ofNat, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 16)]

private theorem scale_le {n d : ℝ} (hn : 1 ≤ n) (hd : 0 ≤ d) (hu : d ≤ 1/2) :
    (n^2*d) ^ (1/6 : ℝ) ≤ n := by
  have h : n^2*d ≤ n^2 := mul_le_of_le_one_right (sq_nonneg _) (by linarith)
  refine (Real.rpow_le_rpow (mul_nonneg (sq_nonneg _) hd) h (by norm_num : (0:ℝ) ≤ 1/6)).trans ?_
  rw [← Real.rpow_natCast_mul (by linarith : 0 ≤ n)]
  exact (Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (↑(2:ℕ) : ℝ) * (1/6) ≤ 1)).trans_eq
    (Real.rpow_one _)

/-- The adjacent-pair estimate controls the resonances of the second estimate.
The output preserves the prefactor and loses a factor of 1024 in the rate. -/
theorem fold_point {C c n t x : ℝ} (hC : 0 < C) (hc : 0 < c) (hn : 1 ≤ n)
    (h₁ : x ≤ C * Real.exp (-c*n*|t - (round t : ℝ)|^2))
    (h₂ : 0 < |16*t - (round (16*t) : ℝ)| →
      x ≤ C * Real.exp (-c * (n^2 * |16*t - (round (16*t) : ℝ)|) ^ (1/6 : ℝ))) :
    x ≤ C * Real.exp (-(c/1024) * (n^2 * |t - (round t : ℝ)|) ^ (1/6 : ℝ)) := by
  let d := |t - (round t : ℝ)|
  have hd : 0 ≤ d := abs_nonneg _
  rcases lt_or_ge d (1/32) with h | h
  · rw [near_integer h] at h₂
    rcases hd.eq_or_lt with hzero | hp
    · change x ≤ C * Real.exp (-c*n*d^2) at h₁
      change x ≤ C * Real.exp (-(c/1024) * (n^2*d) ^ (1/6 : ℝ))
      simpa [← hzero, Real.zero_rpow (by norm_num : (1/6:ℝ) ≠ 0)] using h₁
    refine (h₂ (mul_pos (by norm_num) hp)).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rw [Real.exp_le_exp, neg_mul, neg_mul, neg_le_neg_iff]
    apply mul_le_mul (by linarith : c/1024 ≤ c) _ (by positivity) hc.le
    exact Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left (show d ≤ 16*d by linarith) (sq_nonneg _)) (by norm_num)
  · refine h₁.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rw [Real.exp_le_exp, neg_mul, neg_mul, neg_mul, neg_le_neg_iff]
    have hsq : 1/1024 ≤ d^2 := by nlinarith
    calc
      _ ≤ (c/1024)*n := mul_le_mul_of_nonneg_left (scale_le hn hd (abs_sub_round t)) (by positivity)
      _ = c*n*(1/1024) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)

/-- Uniform decay for positive integer sizes and every real frequency. -/
theorem fold_decay {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ A a : ℝ, 0 < A ∧ 0 < a ∧ ∀ {n : ℕ} {t x : ℝ}, 0 < n →
    x ≤ C * Real.exp (-c*n*|t - (round t : ℝ)|^2) →
    (0 < |16*t - (round (16*t) : ℝ)| →
      x ≤ C * Real.exp (-c * ((n:ℝ)^2 * |16*t - (round (16*t) : ℝ)|) ^ (1/6 : ℝ))) →
    x ≤ A * Real.exp (-a * ((n:ℝ)^2 * |t - (round t : ℝ)|) ^ (1/6 : ℝ)) := by
  refine ⟨C, c/1024, hC, by positivity, ?_⟩
  intro n t x hn
  exact fold_point hC hc (by exact_mod_cast hn : 1 ≤ (n : ℝ))

end Adjacency
