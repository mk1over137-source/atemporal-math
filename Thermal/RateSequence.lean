/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateBalanceControl

@[expose] public section

/-!
# A finite sum for the scaled logarithmic curvature
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

/-- Scaled second derivative of the finite Euler log Gamma approximant
at 1+x. The first summand corresponds to j=1 even when N=0. -/
def eulerP (N : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (N + 1), x ^ 2 / (x + (i + 1 : ℝ)) ^ 2

/-- Derivative summand with j=i+1. -/
def eulerSlope (i : ℕ) (x : ℝ) : ℝ :=
  2 * x * (i + 1 : ℝ) / (x + (i + 1 : ℝ)) ^ 3

/-- Partial sum of the derivative terms. -/
def eulerRate (N : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (N + 1), eulerSlope i x

theorem eulerP_derivative (N : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (eulerP N) (eulerRate N x) x := by
  unfold eulerP eulerRate
  refine HasDerivAt.fun_sum
    (A := fun (i : ℕ) t => t ^ 2 / (t + (i + 1 : ℝ)) ^ 2) ?_
  intro i _
  have hr : 0 < x + (i + 1 : ℝ) := by positivity
  have h := hasDerivAt_id' x
  convert (h.fun_pow 2).fun_div ((h.add_const (i + 1 : ℝ)).fun_pow 2)
    (pow_ne_zero 2 hr.ne') using 1
  unfold eulerSlope
  norm_num
  field_simp
  ring
end Thermal.Stability.Rate
