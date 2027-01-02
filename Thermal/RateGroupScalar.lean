/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateFitMain

@[expose] public section

/-!
# The two-term log-sum inequality including zero numerators

Test both likelihood ratios against the same positive tilt.
Their linear remainders cancel at the pooled ratio.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {x y a b t : ℝ}

theorem linear_entropy (hx : 0 ≤ x) (ha : 0 < a) (ht : 0 < t) :
    x * log t + x - a * t ≤ x * log (x / a) := by
  rcases hx.eq_or_lt with h | h
  · simp [← h, (mul_pos ha ht).le]
  have hp := mul_pos ha ht
  have h₁ := sqrt_gap_le h.le hp
  rw [log_div h.ne' hp.ne', log_mul ha.ne' ht.ne'] at h₁
  rw [log_div h.ne' ha.ne']
  linarith only [h₁, sq_nonneg (√x - √(a * t))]

theorem pair_log_sum (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 < a) (hb : 0 < b) :
    (x + y) * log ((x + y) / (a + b)) ≤ x * log (x / a) + y * log (y / b) := by
  rcases (add_nonneg hx hy).eq_or_lt with h | h
  · have hx' : x = 0 := by linarith
    have hy' : y = 0 := by linarith
    simp [hx', hy']
  have hp := add_pos ha hb
  have ht := div_pos h hp
  have he := mul_div_cancel₀ (x + y) hp.ne'
  linarith only [linear_entropy hx ha ht, linear_entropy hy hb ht, he]

end Thermal.Stability.Rate
