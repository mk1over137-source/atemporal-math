/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.Chords

@[expose] public section

/-!
# The positive-time Abel and Poisson fields

The frequency at index k is k + 1. The defaults at nonpositive times are
measurable and keep all bounds global without changing either one-sided limit.
-/

open Real MeasureTheory Set Filter Topology

noncomputable section

namespace Thermal.Poisson

/-- Radially regularised potential. -/
def V (t : ℕ → ℂ) (s : ℝ) (x : Circle) : ℝ :=
  if 0 < s then ∑' k : ℕ, (abelMode t s k * (x : ℂ) ^ (k + 1)).re else 0

/-- Logarithmic potential derivative at positive time. -/
def V' (t : ℕ → ℂ) (s : ℝ) (x : Circle) : ℝ :=
  -(∑' k : ℕ, (radialMode t s k * (x : ℂ) ^ (k + 1)).re)

/-- Poisson regularisation of the density in Haar probability units. -/
def p (n : ℕ) (t : ℕ → ℂ) (s : ℝ) (x : Circle) : ℝ :=
  if 0 < s then 1 + 2 / (n : ℝ) * ∑' k : ℕ, (radialMode t s k * (x : ℂ) ^ (k + 1)).re else 1

/-- Generator applied to the regularised density at positive time. -/
def p' (n : ℕ) (t : ℕ → ℂ) (s : ℝ) (x : Circle) : ℝ :=
  -(2 / (n : ℝ) * ∑' k : ℕ, ((k : ℝ) + 1) * (radialMode t s k * (x : ℂ) ^ (k + 1)).re)

variable {t : ℕ → ℂ} {s : ℝ}

private theorem half_time {a : ℝ} (hs : 0 < s) :
    a * exp (-a * s) ≤ 2 / s * exp (-a * (s / 2)) := by
  rw [show -a * s = -a * (s / 2) + -a * (s / 2) by ring, exp_add, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  rw [show -a * (s / 2) = -(a * (s / 2)) by ring, Real.exp_neg,
    ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) hs]
  linarith only [Real.add_one_le_exp (a * (s / 2))]

/-- Every fixed angular derivative has absolutely summable coefficients. -/
theorem abel_summable (ht : Summable fun k : ℕ => ((k : ℝ) + 1) * ‖t k‖ ^ 2)
    (hs : 0 < s) (m : ℕ) :
    Summable fun k : ℕ => ((k : ℝ) + 1) ^ m * ‖abelMode t s k‖ := by
  induction m generalizing s with
  | zero => simpa using summable_abelMode ht hs
  | succ m ih =>
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _ ((ih (half_pos hs)).mul_left (2 / s))
    intro k
    simp only [abelMode, norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _), pow_succ]
    simp only [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [mul_assoc, mul_comm (2 / s), mul_assoc]
    exact mul_le_mul_of_nonneg_left (half_time hs) (by positivity)

theorem radial_eq (t : ℕ → ℂ) (s : ℝ) (k : ℕ) :
    radialMode t s k = ((k : ℝ) + 1) • abelMode t s k := by
  rw [radialMode, abelMode, mul_smul]

theorem radial_summable (ht : Summable fun k : ℕ => ((k : ℝ) + 1) * ‖t k‖ ^ 2)
    (hs : 0 < s) (m : ℕ) :
    Summable fun k : ℕ => ((k : ℝ) + 1) ^ m * ‖radialMode t s k‖ := by
  refine (abel_summable ht hs (m + 1)).congr fun k => ?_
  rw [radial_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), pow_succ, mul_assoc]

end Thermal.Poisson
