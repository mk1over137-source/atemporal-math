/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingEntropyDepth

@[expose] public section

/-!
# Limit of a centred two-pole reference and its entropy loss
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

open Mobius
open scoped ComplexConjugate

variable {m : ℕ} {x : ℕ → ℝ} {a b : ℕ → ℂ}

theorem separation_decay (ha : ∀ j, ‖a j‖ < 1) (hb : ∀ j, ‖b j‖ < 1)
    (hx : Tendsto x atTop atTop)
    (h : Tendsto (fun j => x j + log (separation (a j) (b j))) atTop (𝓝 0)) :
    Tendsto (fun j => separation (a j) (b j)) atTop (𝓝 0) := by
  have he := (Real.continuous_exp.continuousAt.tendsto.comp h).mul
    (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hx))
  rw [mul_zero] at he
  refine he.congr fun j => ?_
  dsimp only [Function.comp_apply]
  have hp : 0 < separation (a j) (b j) :=
    div_pos (mul_pos (numerator (ha j)) (numerator (hb j)))
      (sq_pos_of_pos (pole_dist (ha j) (hb j)))
  rw [← exp_add, add_comm (x j), add_neg_cancel_right, exp_log hp]

private theorem radial_error (m : ℕ) (u v : ℂ) :
    |‖u‖ - m * ‖v‖| ≤ ‖u + m * v‖ := by
  have h := abs_norm_sub_norm_le u (-(m : ℂ) * v)
  rwa [norm_mul, norm_neg, Complex.norm_natCast, neg_mul, sub_neg_eq_add] at h

private theorem radial_estimate (hm : 0 < m) {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    (1 - ‖u‖ ^ 2) ^ 2 ≤ 4 * separation u v + 2 * ‖u + m * v‖ := by
  have hp : 0 < separation u v := div_pos (mul_pos (numerator hu) (numerator hv))
    (sq_pos_of_pos (pole_dist hu hv))
  have hc := norm_sub_le (1 : ℂ) (u * conj v)
  rw [norm_one, norm_mul, Complex.norm_conj] at hc
  have hd : ‖1 - u * conj v‖ ≤ 2 := by
    linarith only [hc, hv, mul_le_of_le_one_left (norm_nonneg v) hu.le]
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2) hp.le
  nth_rw 1 [separation] at he
  rw [div_mul_cancel₀ _ (sq_pos_of_pos (pole_dist hu hv)).ne'] at he
  have h₁ : ‖v‖ - ‖u‖ ≤ ‖u + m * v‖ := by
    linarith only [(abs_le.mp (radial_error m u v)).1,
      le_mul_of_one_le_left (norm_nonneg v) (by exact_mod_cast hm : 1 ≤ (m : ℝ))]
  have h₂ : ‖v‖ ^ 2 - ‖u‖ ^ 2 ≤ 2 * ‖u + m * v‖ := by
    rw [sq_sub_sq]
    have hh := mul_le_mul_of_nonneg_left h₁ (add_nonneg (norm_nonneg v) (norm_nonneg u))
    have ht := mul_le_mul_of_nonneg_right (by linarith only [hu, hv] : ‖v‖ + ‖u‖ ≤ 2)
      (norm_nonneg (u + m * v))
    linarith only [hh, ht]
  linarith only [he, mul_le_mul_of_nonneg_left h₂ (numerator hu).le,
    mul_nonneg (sq_nonneg ‖u‖) (norm_nonneg (u + m * v))]

theorem radii_limit (hm : 0 < m) (ha : ∀ j, ‖a j‖ < 1) (hb : ∀ j, ‖b j‖ < 1)
    (hs : Tendsto (fun j => separation (a j) (b j)) atTop (𝓝 0))
    (hc : Tendsto (fun j => ‖a j + m * b j‖) atTop (𝓝 0)) :
    Tendsto (fun j => ‖a j‖) atTop (𝓝 1) ∧
      Tendsto (fun j => ‖b j‖) atTop (𝓝 (m : ℝ)⁻¹) := by
  have hh := (hs.const_mul 4).add (hc.const_mul 2)
  rw [mul_zero, mul_zero, zero_add] at hh
  have hl := (squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun j => radial_estimate hm (ha j) (hb j)) hh).sqrt
  simp only [sqrt_zero, sqrt_sq (numerator (ha _)).le] at hl
  have hu : Tendsto (fun j => ‖a j‖) atTop (𝓝 1) := by
    have ht := (hl.const_sub 1).sqrt
    simpa only [sub_sub_cancel, sub_zero, sqrt_one, sqrt_sq (norm_nonneg _)] using ht
  have he : Tendsto (fun j => ‖a j‖ - m * ‖b j‖) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hc)
    exact Eventually.of_forall fun j => radial_error m (a j) (b j)
  have hr := (hu.sub he).div_const (m : ℝ)
  simpa only [sub_zero, one_div, sub_sub_cancel, mul_div_cancel_left₀ _
    (Nat.cast_pos.mpr hm : (0 : ℝ) < m).ne'] using And.intro hu hr

private theorem denominator_error (m : ℕ) (u : ℂ) {v : ℂ} (hv : ‖v‖ < 1) :
    |‖1 - u * conj v‖ - (1 + m * ‖v‖ ^ 2)| ≤ ‖u + m * v‖ := by
  have h := abs_norm_sub_norm_le (1 - u * conj v) (((1 + m * ‖v‖ ^ 2 : ℝ)) : ℂ)
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h
  have he : 1 - u * conj v - (((1 + m * ‖v‖ ^ 2 : ℝ)) : ℂ) = -(u + m * v) * conj v := by
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
      Complex.ofReal_one, ← Complex.mul_conj']
    ring
  rw [he, norm_mul, norm_neg, Complex.norm_conj] at h
  exact h.trans (mul_le_of_le_one_right (norm_nonneg _) hv.le)

theorem denominator_limit (hm : 0 < m) (hb : ∀ j, ‖b j‖ < 1)
    (hr : Tendsto (fun j => ‖b j‖) atTop (𝓝 (m : ℝ)⁻¹))
    (hc : Tendsto (fun j => ‖a j + m * b j‖) atTop (𝓝 0)) :
    Tendsto (fun j => ‖1 - a j * conj (b j)‖) atTop (𝓝 (1 + (m : ℝ)⁻¹)) := by
  have hx : Tendsto (fun j => ‖1 - a j * conj (b j)‖ - (1 + m * ‖b j‖ ^ 2)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hc)
    exact Eventually.of_forall fun j => denominator_error m (a j) (hb j)
  have ht := hx.add (((hr.pow 2).const_mul (m : ℝ)).const_add 1)
  have he : (m : ℝ) * (m : ℝ)⁻¹ ^ 2 = (m : ℝ)⁻¹ := by
    rw [sq, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_pos.mpr hm).ne', one_mul]
  simpa only [he, zero_add, sub_add_cancel] using ht

private theorem poleConstant_eq (hm : 0 < m) :
    poleConstant m = ((m : ℝ) - 1) * log (1 - (m : ℝ)⁻¹ ^ 2) + 2 * log (1 + (m : ℝ)⁻¹) := by
  rcases eq_or_ne m 1 with he | he
  · subst m
    norm_num [poleConstant]
  have h : 1 < (m : ℝ) := Nat.one_lt_cast.mpr (by omega)
  have hx := sub_pos.mpr h
  have h₁ : 1 - (m : ℝ)⁻¹ ^ 2 = (m - 1 : ℝ) * (m + 1 : ℝ) / (m : ℝ) ^ 2 := by
    field_simp
    ring
  have h₂ : 1 + (m : ℝ)⁻¹ = (m + 1 : ℝ) / m := by field_simp
  rw [h₁, h₂, log_div (by positivity) (by positivity), log_mul hx.ne' (by positivity),
    log_pow, Nat.cast_ofNat, log_div (by positivity) (by positivity), poleConstant]
  ring

/-- The frame correction, including its vanishing weighted logarithm at m=1. -/
def frameCorrection (m : ℕ) (a b : ℂ) : ℝ :=
  poleConstant m - ((m : ℝ) - 1) * log (1 - ‖b‖ ^ 2) - 2 * log ‖1 - a * conj b‖

theorem frameCorrection_limit (hm : 0 < m) (ha : ∀ j, ‖a j‖ < 1) (hb : ∀ j, ‖b j‖ < 1)
    (hs : Tendsto (fun j => separation (a j) (b j)) atTop (𝓝 0))
    (hc : Tendsto (fun j => ‖a j + m * b j‖) atTop (𝓝 0)) :
    Tendsto (fun j => frameCorrection m (a j) (b j)) atTop (𝓝 0) := by
  have hr := (radii_limit hm ha hb hs hc).2
  have ht := (denominator_limit hm hb hr hc).log (by positivity)
  have h : Tendsto (fun j => ((m : ℝ) - 1) * log (1 - ‖b j‖ ^ 2)) atTop
      (𝓝 (((m : ℝ) - 1) * log (1 - (m : ℝ)⁻¹ ^ 2))) := by
    rcases eq_or_ne m 1 with he | he
    · subst m
      simp
    have h₁ : 1 < (m : ℝ) := Nat.one_lt_cast.mpr (by omega)
    have h₂ : (m : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h₁
    have h₃ := pow_lt_one₀ (by positivity) h₂ (by norm_num : (2 : ℕ) ≠ 0)
    exact (((hr.pow 2).const_sub 1).log (sub_ne_zero.mpr h₃.ne')).const_mul _
  have hl := (h.const_sub (poleConstant m)).sub (ht.const_mul 2)
  rw [poleConstant_eq hm, add_sub_cancel_left, sub_self] at hl
  unfold frameCorrection
  rw [poleConstant_eq hm]
  exact hl

end Thermal.Stability.Rate.Leading
