/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateRealPole

@[expose] public section

/-!
# Uniform tail bounds up to both cut endpoints

Take chordal balls about one. The complement is separated from one and
the ball is separated from minus one by at least three quarters.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {t d : ℝ} {z : Circle}

theorem edge_bound {w : ℝ} (hd : 0 ≤ d) (hw : 3 / 4 ≤ w) :
    3 * d / w ^ 2 ≤ 6 * d := by
  have h : 1 / 2 ≤ w ^ 2 := by
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 4) hw 2]
  rw [div_le_iff₀ (by linarith : 0 < w ^ 2)]
  linarith [mul_le_mul_of_nonneg_left h hd]

theorem north_off (hd : 0 < d) (hl : d ≤ 1 / 2)
    (ht : 3 / 4 ≤ t) (hz : z ∉ Metric.ball (1 : Circle) t) :
    poissonP (-south d) z ≤ 6 * d := by
  have hw : 3 / 4 ≤ dist z 1 := ht.trans (le_of_not_gt (mt Metric.mem_ball.mpr hz))
  have hn : z ≠ 1 := dist_pos.mp (by linarith)
  exact (north_majorants hd hl hn).1.trans (edge_bound hd.le hw)

theorem south_off (hd : 0 < d) (hl : d ≤ 1 / 2)
    (ht : t ≤ 5 / 4) (hz : z ∈ Metric.ball (1 : Circle) t) :
    poissonP (south d) z ≤ 6 * d := by
  have h := dist_triangle_left (1 : Circle) (-1) z
  rw [opposite_distance] at h
  have hw : 3 / 4 ≤ dist z (-1) := by linarith [Metric.mem_ball.mp hz]
  have hn : z ≠ -1 := dist_pos.mp (by linarith)
  exact (south_majorants hd hl hn).1.trans (edge_bound hd.le hw)

end Thermal.Stability.Rate
