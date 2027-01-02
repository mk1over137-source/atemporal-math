/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCrude

@[expose] public section

/-!
# Power estimate for the opposite pole

The width powers add to one. The distance power equals minus one at the
transition, including the shift at the origin.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {d t γ u : ℝ}

theorem shifted_power (hd : 0 < d) (hu : 0 < u) (γ : ℝ) :
    d ^ γ * (32 * d / u ^ 2) ^ (1 - γ) =
      (32 : ℝ) ^ (1 - γ) * d * u ^ (2 * γ - 2) := by
  have hv : u ^ (2 * γ - 2) = ((u ^ 2) ^ (1 - γ))⁻¹ := by
    rw [show 2 * γ - 2 = -((↑(2 : ℕ) : ℝ) * (1 - γ)) by norm_num; ring,
      rpow_neg hu.le, rpow_natCast_mul hu.le]
  have hw : d ^ γ * d ^ (1 - γ) = d := by
    rw [← rpow_add hd, show γ + (1 - γ) = 1 by ring, rpow_one]
  rw [hv, div_rpow (by positivity) (by positivity), mul_rpow (by positivity) hd.le]
  calc
    _ = (32 : ℝ) ^ (1 - γ) * (d ^ γ * d ^ (1 - γ)) * ((u ^ 2) ^ (1 - γ))⁻¹ := by ring
    _ = _ := by rw [hw]

/-- The width-normalized power profile under angular measure. -/
def polePower (d γ : ℝ) (z : Circle) : ℝ :=
  d ^ γ * poissonP (south d) z ^ (1 - γ)

theorem polePower_le (hd : 0 < d) (hl : d ≤ 1 / 2) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (ht : 0 ≤ t) (hp : t ≤ π) :
    polePower d γ (negativeArc t) ≤ 32 * d * (d + t) ^ (2 * γ - 2) := by
  have h := (poissonP_pos (south_interior hd (by linarith)) (negativeArc t)).le
  refine (mul_le_mul_of_nonneg_left
    (rpow_le_rpow h (shifted_kernel hd hl ht hp) (sub_nonneg.mpr hg))
    (rpow_nonneg hd.le γ)).trans ?_
  rw [shifted_power hd (by positivity)]
  gcongr
  exact rpow_le_self_of_one_le (by norm_num) (by linarith)

end Thermal.Stability.Rate
