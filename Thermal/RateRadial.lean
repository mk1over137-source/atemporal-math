/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateExtra

@[expose] public section

/-!
# Radial denominators and a wider comparison kernel

A kernel of angular width D controls the tail of the one of width d.
On the outer region the common squared chord cancels.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius

variable {d D w : ℝ}

/-- Negative real parameter at distance d from the boundary. -/
def south (d : ℝ) : ℂ := -((1 - d : ℝ) : ℂ)

theorem south_norm (h : d ≤ 1) : ‖south d‖ = 1 - d := by
  rw [south, norm_neg, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr h)]

theorem south_interior (hd : 0 < d) (h : d ≤ 1) : ‖south d‖ < 1 := by
  rw [south_norm h]
  exact sub_lt_self _ hd

theorem south_denom (d : ℝ) (z : Circle) :
    ‖1 - south d * (z : ℂ)‖ ^ 2 = d ^ 2 + (1 - d) * dist z (-1) ^ 2 := by
  rw [chord_square, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_mul,
    Complex.normSq_eq_norm_sq (z : ℂ), Circle.norm_coe]
  simp [south, Complex.normSq_apply]
  ring

theorem south_kernel (h : d ≤ 1) (z : Circle) :
    K (south d) z = d * (2 - d) / (d ^ 2 + (1 - d) * dist z (-1) ^ 2) := by
  rw [K, south_norm h, south_denom, show 1 - (1 - d) ^ 2 = d * (2 - d) by ring]

theorem radial_lower (hD : 0 < D) (hg : D ≤ 1) (hw : D ≤ w) :
    D / w ^ 2 ≤ D * (2 - D) / (D ^ 2 + (1 - D) * w ^ 2) := by
  have hp : 0 < w := hD.trans_le hw
  have hv : 0 ≤ 1 - D := sub_nonneg.mpr hg
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hsq := pow_le_pow_left₀ hD.le hw 2
  linarith only [mul_le_mul_of_nonneg_left hsq hD.le]

theorem radial_upper (hd : 0 < d) (hg : d ≤ 1 / 2) (hw : 0 < w) :
    d * (2 - d) / (d ^ 2 + (1 - d) * w ^ 2) ≤ 3 * d / w ^ 2 := by
  have hv : 0 < 1 - d := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h : 2 - d ≤ 3 * (1 - d) := by linarith
  linarith only [mul_le_mul_of_nonneg_left h (mul_pos hd (sq_pos_of_pos hw)).le,
    pow_nonneg hd.le 3]

/-- At and beyond distance D, majorize the narrow kernel by a small
multiple of the wider one. Both widths are measured from the unit circle. -/
theorem poissonP_widen (hd : 0 < d) (hg : d ≤ 1 / 2) (hD : 0 < D) (h : D ≤ 1)
    {z : Circle} (hz : D ≤ dist z (-1)) :
    poissonP (south d) z ≤ 3 * d / D * poissonP (south D) z := by
  rw [poissonP, poissonP, mul_left_comm (3 * d / D), south_kernel (by linarith : d ≤ 1),
    south_kernel h]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr two_pi_pos).le
  apply (radial_upper hd hg (hD.trans_le hz)).trans
  calc
    _ = 3 * d / D * (D / dist z (-1) ^ 2) := by rw [← mul_div_assoc, div_mul_cancel₀ _ hD.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (radial_lower hD h hz) (by positivity)

end Thermal.Stability.Rate
