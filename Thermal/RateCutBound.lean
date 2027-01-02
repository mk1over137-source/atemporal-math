/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCutScalar

@[expose] public section

/-!
# Geometry of an ordered pair separated by an admissible cut

Averaging the shifted interaction will be controlled by the
unlabelled moment, with no restriction on atoms.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {x y : Circle}

theorem antipodal_cost (x y : Circle) :
    2 - dist x y ≤ dist x 1 ^ 2 + dist y (-1) ^ 2 := by
  have he : dist (-y) 1 = dist y (-1) := by
    have h : dist (-y) (-(-1 : Circle)) = dist y (-1) := by
      change dist ((-y : Circle) : ℂ) ((-(-1) : Circle) : ℂ) = dist (y : ℂ) ((-1 : Circle) : ℂ)
      rw [Circle.coe_neg, Circle.coe_neg, dist_neg_neg]
    rwa [neg_neg] at h
  have ht := dist_triangle_right x (-y) 1
  rw [he] at ht
  have hu := pow_le_pow_left₀ dist_nonneg ht 2
  have hh := mul_nonneg (dist_nonneg (x := x) (y := y)) (sub_nonneg.mpr (chord_le_two x y))
  linarith only [antipodal_squares x y, hu, hh, sq_nonneg (dist x 1 - dist y (-1))]

theorem axis_left (hx : dist x 1 ≤ 5 / 4) : dist x 1 ^ 2 ≤ 8 * axisCost x := by
  have hs := pow_le_pow_left₀ dist_nonneg hx 2
  unfold axisCost
  rcases le_total (dist x 1 ^ 2) (dist x (-1) ^ 2) with h | h
  · rw [min_eq_left h]
    linarith only [sq_nonneg (dist x 1)]
  rw [min_eq_right h]
  linarith only [hs, antipodal_squares x 1]

theorem axis_right (hy : 3 / 4 ≤ dist y 1) : dist y (-1) ^ 2 ≤ 8 * axisCost y := by
  have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 4) hy 2
  unfold axisCost
  rcases le_total (dist y 1 ^ 2) (dist y (-1) ^ 2) with h | h
  · rw [min_eq_left h]
    linarith only [hs, antipodal_squares y 1]
  rw [min_eq_right h]
  linarith only [sq_nonneg (dist y (-1))]
end Thermal.Stability.Rate
