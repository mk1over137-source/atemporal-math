/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateFailure

@[expose] public section

/-!
# A uniform entropy test for logarithmic distance

Both signs use the same majorant. Keep the signed log likelihood
inside it to obtain a relative entropy after integration.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {x c t : ℝ}

theorem likelihood_singular (hx : 0 ≤ x) (hc : 0 < c) (ht : 0 < t) :
    x * -log t ≤ 2 * (x * log (x / c)) + 2 * c * t ^ (-(1 / 2 : ℝ)) := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul, mul_zero, zero_add]
    positivity
  have he := add_one_le_exp (log t * (-(1 / 2)) - log (x / c))
  rw [exp_sub, exp_log (div_pos h hc), ← rpow_def_of_pos ht, div_div_eq_mul_div,
    le_div_iff₀ h] at he
  linarith only [he, h]

theorem likelihood_chord (hx : 0 ≤ x) (hc : 0 < c) (ht : 0 < t) (hu : t ≤ 2) :
    ‖x * -log t‖ ≤ 2 * (x * log (x / c)) + 2 * c + 2 * c * t ^ (-(1 / 2 : ℝ)) := by
  have hm := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hc.le)
    (rpow_nonneg ht.le (-(1 / 2)))
  rw [norm_eq_abs, abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left ((log_le_self ht.le).trans hu) hx, hm,
      sqrt_gap_le hx hc, sq_nonneg (√x - √c)]
  linarith only [likelihood_singular hx hc ht, hc]

end Thermal.Stability.Rate
