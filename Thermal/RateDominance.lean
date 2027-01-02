/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateLower

@[expose] public section

/-!
# Complementary pointwise bounds at the two poles

Keep a bound proportional to the width far from a pole. Near a pole,
use a width-independent bound whose square root is integrable.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius

variable {d w : ℝ} {z : Circle}

theorem radial_coarse (hd : 0 < d) (hg : d ≤ 1 / 2) (hw : 0 < w) :
    d * (2 - d) / (d ^ 2 + (1 - d) * w ^ 2) ≤ 3 / w := by
  have hp : 0 < 1 - d := by linarith
  have h : d * w ≤ d ^ 2 + (1 - d) * w ^ 2 := by
    linarith only [sq_nonneg (d - w), sq_nonneg d,
      mul_le_mul_of_nonneg_right hg (sq_nonneg w)]
  rw [div_le_div_iff₀ (by positivity) hw]
  linarith only [h, mul_pos hd hw, mul_nonneg (sq_nonneg d) hw.le]

theorem poissonP_le_kernel {a : ℂ} (ha : ‖a‖ < 1) (z : Circle) :
    poissonP a z ≤ K a z := by
  apply mul_le_of_le_one_left (K_pos ha z).le
  exact inv_le_one_of_one_le₀ (by linarith [pi_gt_three])

theorem south_majorants (hd : 0 < d) (hg : d ≤ 1 / 2) (hz : z ≠ -1) :
    poissonP (south d) z ≤ 3 * d / dist z (-1) ^ 2 ∧
      poissonP (south d) z ≤ 3 / dist z (-1) := by
  have h1 : d ≤ 1 := by linarith
  have h := poissonP_le_kernel (south_interior hd h1) z
  rw [south_kernel h1] at h
  exact ⟨h.trans (radial_upper hd hg (dist_pos.mpr hz)),
    h.trans (radial_coarse hd hg (dist_pos.mpr hz))⟩

theorem poissonP_reflect (a : ℂ) (z : Circle) : poissonP (-a) z = poissonP a (-z) := by
  rw [poissonP, poissonP, K, K, norm_neg, Circle.coe_neg, mul_neg, neg_mul]

theorem north_majorants (hd : 0 < d) (hg : d ≤ 1 / 2) (hz : z ≠ 1) :
    poissonP (-south d) z ≤ 3 * d / dist z 1 ^ 2 ∧
      poissonP (-south d) z ≤ 3 / dist z 1 := by
  have he : dist (-z) (-1) = dist z 1 := by
    change dist ((-z : Circle) : ℂ) ((-1 : Circle) : ℂ) = dist (z : ℂ) ((1 : Circle) : ℂ)
    rw [Circle.coe_neg, Circle.coe_neg, dist_neg_neg]
  have hne : -z ≠ -1 := dist_pos.mp (he.symm ▸ dist_pos.mpr hz)
  rw [poissonP_reflect, ← he]
  exact south_majorants hd hg hne

theorem away_from_one_pole (z : Circle) : 1 ≤ dist z 1 ∨ 1 ≤ dist z (-1) := by
  have h := dist_triangle_left (1 : Circle) (-1) z
  rw [opposite_distance] at h
  by_cases hz : 1 ≤ dist z 1
  · exact Or.inl hz
  exact Or.inr (by linarith)

end Thermal.Stability.Rate
