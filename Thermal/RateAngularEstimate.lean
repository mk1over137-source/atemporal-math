/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCenterShift

@[expose] public section

/-!
# One shift controls both caps
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius

variable {α R : ℝ}

theorem cap_depth (ha : 0 < α) (hb : α ≤ 1 / 8) (hr : 0 < R) (hs : R ≤ 1 / 2) :
    0 < α * R ∧ α * R ≤ 1 / 2 := by
  exact ⟨mul_pos ha hr, (mul_le_of_le_one_left hr.le (by linarith : α ≤ 1)).trans hs⟩

theorem radial_caps (ha : 0 < α) (hr : 0 < R) (hd : α * R ≤ 1 / 2) (z : Circle) :
    let T := shift (south_interior (mul_pos ha hr) (by linarith))
    (dist z (-1) < α ^ 2 * R → dist (T z) (-1) ≤ 2 * α) ∧
    (R ≤ dist z (-1) → dist (T z) 1 ≤ 4 * α) := by
  have hu : α * R ≤ 1 := by linarith
  have he := south_denom (α * R) z
  have hp := pole_denom (south_interior (mul_pos ha hr) hu) z
  obtain ⟨hi, ho⟩ := south_chords (mul_pos ha hr) hu z
  have hx := dist_nonneg (x := z) (y := (-1 : Circle))
  constructor
  · intro hz
    rw [hi, div_le_iff₀ hp]
    have hl : α * R ≤ ‖1 - south (α * R) * (z : ℂ)‖ := by
      nlinarith only [hp, he, mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (dist z (-1)))]
    linarith only [hz, mul_nonneg (mul_pos ha hr).le hx, mul_le_mul_of_nonneg_left hl ha.le]
  · intro hz
    rw [ho, div_le_iff₀ hp]
    have hl : R / 2 ≤ ‖1 - south (α * R) * (z : ℂ)‖ := by
      have ht := pow_le_pow_left₀ hr.le hz 2
      nlinarith only [hp, he, ht, sq_nonneg (α * R), sq_nonneg R,
        mul_le_mul_of_nonneg_right hd (sq_nonneg (dist z (-1)))]
    linarith only [mul_le_mul_of_nonneg_left hl ha.le,
      mul_le_mul_of_nonneg_left (chord_le_two z 1) (mul_pos ha hr).le]
end Thermal.Stability.Rate
