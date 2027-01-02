/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingCapFactor

@[expose] public section

/-!
# Domination on the prescribed side

A radial approach gives a lower bound on the denominator in terms of the
distance to the limiting pole, uniformly in the depth. Once a coordinate
is on the prescribed side its transformed denominator is bounded below too.
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Cap

variable {a : ℂ} {p y : Circle} {x c γ g : ℝ}

/-- The moving pole lies on the radius of its limiting pole. -/
def radial (a : ℂ) (p : Circle) : Prop := ‖conj a - (p : ℂ)‖ ≤ 1 - ‖a‖

theorem radial_pole (hx : 0 ≤ x) : radial (poleAt x) 1 := by
  rw [radial, poleAt_norm hx, poleAt, Complex.conj_ofReal, Circle.coe_one,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, sub_right_comm,
    sub_self, zero_sub, norm_neg, Real.norm_of_nonneg (show 0 ≤ width x from (exp_pos _).le)]
  linarith

theorem radial.neg (hr : radial a p) : radial (-a) (-p) := by
  rw [radial, Circle.coe_neg, map_neg, neg_sub_neg, norm_sub_rev, norm_neg]
  exact hr

theorem radial.den_lower (hr : radial a p) (z : Circle) : dist z p ≤ 2 * den a z := by
  have h := norm_sub_norm_le (z : ℂ) (conj a)
  rw [Circle.norm_coe, Complex.norm_conj, norm_numerator] at h
  change dist (z : ℂ) (p : ℂ) ≤ _
  have h' := norm_sub_le_norm_sub_add_norm_sub (z : ℂ) (conj a) (p : ℂ)
  rw [norm_numerator] at h'
  rw [Complex.dist_eq, den]
  unfold radial at hr
  linarith only [h, h', hr]

theorem radial.safe (hr : radial a p) {z : Circle} (hz : 3 / 4 ≤ dist z p) :
    1 / 4 ≤ den a z := by linarith only [hz, hr.den_lower z]

theorem stretch_bound (ha : ‖a‖ < 1) (hr : radial a p) (hy : y ≠ p)
    (hz : 3 / 4 ≤ dist (move a y) p) : stretch a y ≤ 16 / dist y p := by
  have hd := dist_pos.mpr hy
  rw [stretch, div_le_div_iff₀ (mul_pos (den_pos ha y) (den_pos ha _)) hd]
  have he : 1 + ‖a‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg a]
  have hb := mul_le_mul_of_nonneg_left (hr.safe hz) (den_pos ha y).le
  linarith only [hr.den_lower y, hb, mul_le_mul_of_nonneg_right he hd.le]

theorem leakage_bound (ha : ‖a‖ < 1) (hr : radial a p)
    (hz : 3 / 4 ≤ dist (move a y) p) : leakage a y ≤ 64 := by
  have h := hr.safe hz
  have hu := den_pos ha (move a y)
  have hv := den_pos (opposite ha) (move a y)
  have hn := numerator ha
  rw [leakage, poissonP, poissonP, mul_div_mul_left _ _ (inv_ne_zero two_pi_pos.ne'), K, K,
    norm_neg]
  let z := move a y
  change ((1 - ‖a‖ ^ 2) / den a z ^ 2) / ((1 - ‖a‖ ^ 2) / den (-a) z ^ 2) ≤ 64
  have hl : den (-a) z ≤ 8 * den a z := by
    have he : den (-a) z ≤ 1 + ‖-a‖ := pole_denom_upper (-a) z
    rw [norm_neg] at he
    linarith only [he, ha, h]
  field_simp
  rw [div_le_iff₀ (pow_pos hu 2)]
  nlinarith only [pow_le_pow_left₀ hv.le hl 2]

theorem correction_bound (ha : ‖a‖ < 1) (hr : radial a p) (hc : 0 ≤ c)
    (hγ : 0 ≤ γ) (hz : 3 / 4 ≤ dist (move a y) p) :
    correction a c γ y ≤ 1 + c * 64 := by
  have hl : 1 ≤ 1 + c * leakage a y := le_add_of_nonneg_right
    (mul_nonneg hc (leakage_pos ha y).le)
  apply le_trans (Real.rpow_le_rpow_of_exponent_le hl (sub_le_self 1 hγ))
  rw [Real.rpow_one]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (leakage_bound ha hr hz) hc) _

/-- Domination by any fixed larger exponent up to the transition. -/
theorem factor_bound (ha : ‖a‖ < 1) (hr : radial a p) (hc : 0 ≤ c)
    (hγ : 0 ≤ γ) (hl : γ ≤ g) (hg : g ≤ 1 / 2) (hy : y ≠ p)
    (hz : 3 / 4 ≤ dist (move a y) p) :
    factor a c γ y ≤ (16 * (1 + c * 64)) * dist y p ^ (2 * -g) := by
  have hd := dist_pos.mpr hy
  have he : 1 ≤ 16 / dist y p := by
    rw [le_div_iff₀ hd]
    linarith [chord_le_two y p]
  have hs := (rpow_le_rpow (stretch_pos ha y).le (stretch_bound ha hr hy hz)
    (show 0 ≤ 2 * γ by positivity)).trans
      (rpow_le_rpow_of_exponent_le he (show 2 * γ ≤ 2 * g by linarith))
  refine (mul_le_mul hs (correction_bound ha hr hc hγ hz) (correction_pos ha hc γ y).le
    (by positivity)).trans ?_
  rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 16) hd.le, mul_neg,
    Real.rpow_neg hd.le, div_eq_mul_inv, mul_right_comm]
  have h16 := rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16)
    (show 2 * g ≤ 1 by linarith)
  rw [Real.rpow_one] at h16
  gcongr

end Thermal.Stability.Rate.Leading.Cap
