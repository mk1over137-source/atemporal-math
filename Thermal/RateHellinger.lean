/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateDominance

@[expose] public section

/-!
# An integrable majorant for the scaled affinity

Divide the geometric mean of opposite Poisson densities by the square
root of the width. The bound is needed only off the two poles.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {u v p q d : ℝ} {z : Circle}

/-- Geometric mean with the small scale removed. -/
def scaledRoot (d : ℝ) (z : Circle) : ℝ :=
  √(poissonP (-south d) z * poissonP (south d) z / d)

/-- The inverse half power, with the value at the pole immaterial. -/
def halfChord (a z : Circle) : ℝ := dist z a ^ (-(1 / 2 : ℝ))

theorem halfChord_nonneg (a z : Circle) : 0 ≤ halfChord a z :=
  rpow_nonneg dist_nonneg _

theorem halfChord_int (ν : Measure Circle) [ν.IsHaarMeasure] (a : Circle) :
    Integrable (halfChord a) ν := by
  unfold halfChord
  simpa only [dist_comm a] using Poisson.singular_integrable ν a

theorem root_bound (hd : 0 < d) (hu : 1 ≤ u) (hv : 0 < v) (hq : 0 ≤ q)
    (he : p ≤ 3 * d / u ^ 2) (hf : q ≤ 3 / v) :
    √(p * q / d) ≤ 3 * v ^ (-(1 / 2 : ℝ)) := by
  have hu' : 1 ≤ u ^ 2 := by nlinarith
  have hp := he.trans (div_le_self (by positivity) hu')
  have hb : p * q / d ≤ 9 / v := by
    rw [div_le_iff₀ hd]
    refine (mul_le_mul hp hf hq (by positivity)).trans_eq ?_
    ring
  refine (sqrt_le_sqrt hb).trans_eq ?_
  rw [sqrt_div (by norm_num : (0 : ℝ) ≤ 9), show √(9 : ℝ) = 3 by norm_num,
    sqrt_eq_rpow, rpow_neg hv.le, div_eq_mul_inv]

theorem scaledRoot_bound (hd : 0 < d) (hg : d ≤ 1 / 2)
    (hz : z ≠ 1) (hw : z ≠ -1) :
    ‖scaledRoot d z‖ ≤ 3 * (halfChord 1 z + halfChord (-1) z) := by
  have ha := south_interior hd (by linarith)
  have hb : ‖-south d‖ < 1 := by rwa [norm_neg]
  obtain ⟨hp, hp'⟩ := north_majorants hd hg hz
  obtain ⟨hq, hq'⟩ := south_majorants hd hg hw
  rw [scaledRoot, Real.norm_of_nonneg (sqrt_nonneg _), mul_add]
  rcases away_from_one_pole z with h | h
  · refine (root_bound hd h (dist_pos.mpr hw) (poissonP_pos ha z).le hp hq').trans ?_
    exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (halfChord_nonneg _ _))
  rw [mul_comm (poissonP (-south d) z)]
  refine (root_bound hd h (dist_pos.mpr hz) (poissonP_pos hb z).le hq hp').trans ?_
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (halfChord_nonneg _ _))

theorem scaledRoot_measurable (hd : 0 < d) (hg : d ≤ 1) : Measurable (scaledRoot d) := by
  have ha := south_interior hd hg
  have hb : ‖-south d‖ < 1 := by rwa [norm_neg]
  exact ((((poissonP_continuous hb).mul (poissonP_continuous ha)).div_const d).sqrt).measurable

end Thermal.Stability.Rate
