/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateTailBound

@[expose] public section

/-!
# Comparing a fitted pole with a reference pole

Move the reference to zero. If the new parameter lies in the closed
half disk, the relative density is bounded uniformly, even for a
nonreal displacement.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius

variable {u a : ℂ}

theorem half_kernel (ha : ‖a‖ ≤ 1 / 2) (z : Circle) : K a z ≤ 4 := by
  have h := norm_sub_norm_le (1 : ℂ) (a * (z : ℂ))
  rw [norm_one, norm_mul, Circle.norm_coe, mul_one] at h
  have hl : 1 / 2 ≤ ‖1 - a * (z : ℂ)‖ := by linarith
  have hp := pole_denom (show ‖a‖ < 1 by linarith) z
  rw [K, div_le_iff₀ (sq_pos_of_pos hp)]
  nlinarith [sq_nonneg ‖a‖, pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hl 2]

theorem poisson_near_le (hu : ‖u‖ < 1) (ha : ‖a‖ < 1) (h : ‖pole u a‖ ≤ 1 / 2)
    (z : Circle) : poissonP a z ≤ 4 * poissonP u z := by
  have hs := half_kernel h (shift hu z)
  have ht := mul_le_mul_of_nonneg_left hs (K_pos hu z).le
  rw [kernel_shift hu ha, mul_comm] at ht
  rw [poissonP, poissonP, mul_left_comm (4 : ℝ)]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

end Thermal.Stability.Rate
