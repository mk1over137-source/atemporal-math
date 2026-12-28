/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
-/
import Thermal.CayleyTransfer
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# The logarithmic moment under inverse Cayley transport

Finite entropy in angle measure gives a finite logarithmic moment on
the line. The square root of the weight inside the logarithm is
integrable against the Cayley Jacobian.
-/

open Real MeasureTheory Filter

noncomputable section

namespace Thermal.Cayley

private theorem weight_tail (x : ℝ) :
    jac x * exp (log (1 + |x|) / 2) ≤ 4 * (1 + |x|) ^ (-(3 / 2 : ℝ)) := by
  have h : (1 + |x|) ^ 2 ≤ 2 * (1 + x ^ 2) := by
    nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
  have ht : 0 < 1 + |x| := by positivity
  rw [← show log (1 + |x|) * (1 / 2) = log (1 + |x|) / 2 by ring,
    ← rpow_def_of_pos ht, jac, div_mul_eq_mul_div, div_le_iff₀ (LogGas.one_add_sq_pos x)]
  apply (mul_le_mul_iff_of_pos_right (rpow_pos_of_pos ht (3 / 2 : ℝ))).mp
  rw [mul_assoc _ (_ ^ (1 / 2 : ℝ)), ← rpow_add ht, show (1 / 2 + 3 / 2 : ℝ) = 2 by norm_num,
    rpow_two, mul_right_comm _ (1 + x ^ 2), mul_assoc (4 : ℝ) (_ ^ (-(3 / 2 : ℝ))), ← rpow_add ht, neg_add_cancel, rpow_zero]
  linarith

private theorem entropy_weight {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    jac x * a * log (1 + |x|) ≤
      2 * |jac x * (a * log a)| + 8 * (1 + |x|) ^ (-(3 / 2 : ℝ)) := by
  rcases ha.eq_or_lt with h | h
  · rw [← h, mul_zero, zero_mul]
    positivity
  have hh := add_one_le_exp (log (1 + |x|) / 2 - log a)
  rw [exp_sub, exp_log h, le_div_iff₀ h] at hh
  linarith only [mul_le_mul_of_nonneg_left hh (jac_pos x).le, weight_tail x,
    le_abs_self (jac x * (a * log a)), mul_pos (jac_pos x) h]

/-- Unnormalized density in the real coordinate. -/
def lineDensity (ρ : Circle → ℝ) (x : ℝ) := jac x * ρ (point x)

variable {ρ : Circle → ℝ}

theorem measurable_lineDensity (hρ : Measurable ρ) : Measurable (lineDensity ρ) :=
  measurable_jac.mul (hρ.comp measurable_point)

theorem lineDensity_nonneg (h0 : ∀ x, 0 ≤ ρ x) (x : ℝ) : 0 ≤ lineDensity ρ x :=
  mul_nonneg (jac_pos x).le (h0 _)

theorem lineMoment (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (he : Integrable (fun y => ρ y * log (ρ y)) angle) :
    Integrable fun x => lineDensity ρ x * log (1 + |x|) := by
  have hm : Measurable (fun x => lineDensity ρ x * log (1 + |x|)) :=
    (measurable_lineDensity hρ).mul (by fun_prop)
  have hi := (point_change.integrable (hρ.mul (measurable_log.comp hρ))).mp he
  have hj : Integrable (fun x : ℝ => (1 + |x|) ^ (-(3 / 2 : ℝ))) := by
    simpa only [Real.norm_eq_abs] using integrable_one_add_norm (μ := (volume : Measure ℝ))
      (r := 3 / 2) (by norm_num)
  refine ((hi.abs.const_mul 2).add (hj.const_mul 8)).mono' hm.aestronglyMeasurable ?_
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_of_nonneg (mul_nonneg (lineDensity_nonneg h0 x)
    (log_nonneg (le_add_of_nonneg_right (abs_nonneg _))))]
  exact entropy_weight (h0 _) x

end Thermal.Cayley
