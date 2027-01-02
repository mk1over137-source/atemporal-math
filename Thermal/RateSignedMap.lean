/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSignedLaw

@[expose] public section

/-!
# Odd powers approximate the sign of a cut
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

/-- The two values of an axial cut, with ties on the negative side. -/
def cutSign (t : ℝ) (z : Circle) : ℝ := if dist 1 z < t then 1 else -1

theorem power_chord (z w : Circle) (j : ℕ) :
    ‖(z : ℂ) ^ j - (w : ℂ) ^ j‖ ≤ (j : ℝ) * dist z w := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ, add_mul, one_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _
      ((w : ℂ) ^ j * (z : ℂ)) _).trans (add_le_add ?_ ?_)
    · rwa [← sub_mul, norm_mul, Circle.norm_coe, mul_one]
    · rw [← mul_sub, norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul]
      exact (dist_eq_norm (z : ℂ) (w : ℂ)).symm.le

theorem real_power_chord (z w : Circle) (j : ℕ) :
    |((z : ℂ) ^ j).re - ((w : ℂ) ^ j).re| ^ 2 ≤
      (j : ℝ) ^ 2 * dist z w ^ 2 := by
  rw [← Complex.sub_re, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm _).trans (power_chord z w j)) 2

theorem cutSign_sq {j : ℕ} (hj : Odd j) {t : ℝ} (hl : 3 / 4 ≤ t) (hu : t ≤ 5 / 4)
    (z : Circle) :
    |((z : ℂ) ^ j).re - cutSign t z| ^ 2 ≤ 8 * (j : ℝ) ^ 2 * axisCost z := by
  unfold cutSign
  by_cases h : dist 1 z < t
  · have hz : dist z 1 ≤ 5 / 4 := by rw [dist_comm]; exact h.le.trans hu
    have e := real_power_chord z 1 j
    rw [Circle.coe_one, one_pow, Complex.one_re] at e
    rw [ite_eq_left h]
    linarith only [e, mul_le_mul_of_nonneg_left (axis_left hz) (sq_nonneg (j : ℝ))]
  have hz : 3 / 4 ≤ dist z 1 := by rw [dist_comm]; exact hl.trans (le_of_not_gt h)
  have e := real_power_chord z (-1) j
  rw [Circle.coe_neg, Circle.coe_one, hj.neg_one_pow, Complex.neg_re, Complex.one_re] at e
  rw [ite_eq_right h]
  linarith only [e, mul_le_mul_of_nonneg_left (axis_right hz) (sq_nonneg (j : ℝ))]
end Thermal.Stability.Rate
