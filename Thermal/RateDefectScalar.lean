/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEventBound

@[expose] public section

/-!
# An exponential test of a bounded nonnegative observable

Keep the two linear terms until integration. A free positive
parameter will let the entropy pay an arbitrarily small share.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {x y s t : ℝ}

theorem bounded_grow (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : t ≤ 4) :
    exp (s * t) ≤ 1 + s * exp (4 * s) * t := by
  have hp := mul_le_mul_of_nonneg_left (add_one_le_exp (-(s * t))) (exp_pos (s * t)).le
  rw [← exp_add, add_neg_cancel, exp_zero] at hp
  have he := exp_le_exp.mpr (show s * t ≤ 4 * s by nlinarith)
  linarith only [hp, mul_le_mul_of_nonneg_left he (mul_nonneg hs ht)]

theorem bounded_tilt (hx : 0 ≤ x) (hy : 0 < y) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hu : t ≤ 4) :
    s * (t * x) ≤ x * log (x / y) + y - x + s * exp (4 * s) * (t * y) := by
  have h := linear_entropy hx hy (exp_pos (s * t))
  rw [log_exp] at h
  linarith only [h, mul_le_mul_of_nonneg_left (bounded_grow hs ht hu) hy.le]
end Thermal.Stability.Rate
