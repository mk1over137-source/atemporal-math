/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateWindow

@[expose] public section

/-!
# A one-point power bound on the window

Take the same small coefficient for both Poisson densities. The two
powers add to one, so the remaining chord power is explicit.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius

variable {m : ℕ} {d D γ : ℝ} {z : Circle}

theorem first_kernel_lower (hd : 0 < d) (hg : d ≤ 1) (z : Circle) :
    d / 4 ≤ K (-south d) z := by
  have ha : ‖-south d‖ < 1 := by rw [norm_neg]; exact south_interior hd hg
  have hu : ‖1 - -south d * (z : ℂ)‖ ≤ 2 :=
    (pole_denom_upper _ z).trans (by linarith)
  have hs := pow_le_pow_left₀ (norm_nonneg _) hu 2
  rw [K, le_div_iff₀ (sq_pos_of_pos (pole_denom ha z)), norm_neg, south_norm hg]
  linarith only [mul_le_mul_of_nonneg_left hs hd.le, mul_nonneg hd.le (sub_nonneg.mpr hg)]

theorem first_density_lower (hd : 0 < d) (hg : d ≤ 1) (z : Circle) :
    d / (8 * π) ≤ poissonP (-south d) z := by
  rw [poissonP]
  have e : d / (8 * π) = (2 * π)⁻¹ * (d / 4) := by
    field_simp
    norm_num
  rw [e]
  exact mul_le_mul_of_nonneg_left (first_kernel_lower hd hg z) (inv_pos.mpr two_pi_pos).le

theorem other_density_lower (hm : 0 < m) (hd : 0 < d) (hg : d ≤ 1)
    (hz : d ≤ dist z (-1)) :
    d / (8 * π) / dist z (-1) ^ 2 ≤ m * poissonP (south d) z := by
  have hp := poissonP_pos (south_interior hd hg) z
  have h : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  refine le_trans ?_ (le_mul_of_one_le_left hp.le h)
  rw [poissonP, south_kernel hg]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (radial_lower hd hg hz) (inv_pos.mpr two_pi_pos).le)
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  rw [inv_mul_eq_div]
  exact div_le_div_of_nonneg_left hd.le two_pi_pos (by linarith [pi_pos])

theorem complementary_powers {k w : ℝ} (hk : 0 < k) (hw : 0 < w) (γ : ℝ) :
    k ^ γ * (k / w ^ 2) ^ (1 - γ) = k * w ^ (2 * γ - 2) := by
  rw [div_rpow hk.le (sq_nonneg _), ← mul_div_assoc, ← rpow_add hk, add_sub_cancel,
    rpow_one, ← rpow_natCast_mul hw.le, div_eq_mul_inv, ← rpow_neg hw.le]
  push_cast
  ring_nf

theorem window_density (hm : 0 < m) (hd : 0 < d) (h : d ≤ D)
    (hγ : 0 ≤ γ) (hg : γ ≤ 1) (hz : z ∈ window D) :
    d / (8 * π) * dist z (-1) ^ (2 * γ - 2) ≤
      poissonP (-south d) z ^ γ * (m * poissonP (south d) z) ^ (1 - γ) := by
  have h1 : d ≤ 1 := by linarith [hz.1, hz.2]
  have hw : d ≤ dist z (-1) := by linarith [hz.1]
  have hk : 0 < d / (8 * π) := by positivity
  rw [← complementary_powers hk (hd.trans_le hw)]
  exact mul_le_mul (rpow_le_rpow hk.le (first_density_lower hd h1 z) hγ)
    (rpow_le_rpow (by positivity) (other_density_lower hm hd h1 hw) (sub_nonneg.mpr hg))
    (by positivity) (rpow_nonneg (hk.le.trans (first_density_lower hd h1 z)) _)

end Thermal.Stability.Rate
