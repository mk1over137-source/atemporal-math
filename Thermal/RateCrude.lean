/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateFullEstimate

@[expose] public section

/-!
# A shifted angular upper bound at a pole

Retaining the width in the denominator covers the small neighborhood
where the inverse square bound on its own is not integrable.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {d t u : ℝ}

theorem shifted_denom (hl : d ≤ 1 / 2) (ht : 0 ≤ t) (hu : t / 2 ≤ u) :
    (d + t) ^ 2 ≤ 16 * (d ^ 2 + (1 - d) * u ^ 2) := by
  have h : (t / 2) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by positivity) hu _
  nlinarith [sq_nonneg (d - t), sq_nonneg d,
    mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg u)]

theorem shifted_kernel (hd : 0 < d) (hl : d ≤ 1 / 2) (ht : 0 ≤ t) (hp : t ≤ π) :
    poissonP (south d) (negativeArc t) ≤ 32 * d / (d + t) ^ 2 := by
  have h1 : d ≤ 1 := by linarith
  have he := poissonP_le_kernel (south_interior hd h1) (negativeArc t)
  rw [south_kernel h1] at he
  refine he.trans ?_
  have h := shifted_denom hl ht (negativeArc_bounds ht hp).1
  have h0 := sub_nonneg.mpr h1
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (show 2 - d ≤ 2 by linarith) hd.le)
    h (sq_nonneg _) (by positivity)).trans_eq (by ring)

end Thermal.Stability.Rate
