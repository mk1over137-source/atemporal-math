/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTransitionScale

@[expose] public section

/-!
# Uniform negligibility of both endpoint costs
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Transition

open Cap

variable {x γ : ℕ → ℝ} {g d a b : ℝ}

theorem powers_upper (ha : 0 < a) (hb : a ≤ b) (hg : 0 ≤ g) :
    (∫ s in a..b, s ^ (-2 * g)) ≤ (b - a) * a ^ (-2 * g) := by
  have h := intervalIntegral.integral_mono_on hb (powers_int g ha (ha.trans_le hb))
    (intervalIntegrable_const (c := a ^ (-2 * g)))
    (fun _ hs => Real.rpow_le_rpow_of_nonpos ha hs.1 (by linarith : -2 * g ≤ 0))
  rwa [intervalIntegral.integral_const, smul_eq_mul] at h

theorem area_bounds (hg : 0 ≤ g) (hd : 0 < d) (hu : d ≤ 1) :
    core g d ≤ area g d π ∧ area g d π ≤ core g d + π := by
  have ha : 1 ≤ d + π := by linarith only [pi_gt_three, hd]
  have he := intervalIntegral.integral_add_adjacent_intervals (powers_int g hd one_pos)
    (powers_int g one_pos (one_pos.trans_le ha))
  have h₁ := intervalIntegral.integral_nonneg (μ := volume) ha
    (f := fun s => s ^ (-2 * g)) (fun _ hs => Real.rpow_nonneg (one_pos.trans_le hs.1).le _)
  have h₂ := powers_upper one_pos ha hg
  rw [Real.one_rpow, mul_one] at h₂
  rw [area, ← he, core]
  constructor <;> linarith only [h₁, h₂, hu]

theorem interior (hγ : Tendsto γ atTop (𝓝 (1 / 2))) :
    ∀ᶠ k in atTop, 0 < γ k ∧ γ k < 1 :=
  hγ.eventually (Ioo_mem_nhds one_half_pos (by norm_num))

theorem core_width (hγ : Tendsto γ atTop (𝓝 (1 / 2))) (hx : Tendsto x atTop atTop) :
    Tendsto (fun k => width (x k) ^ (-2 * γ k + 1) / core (γ k) (width (x k)))
      atTop (𝓝 0) := by
  have hs := ((matchedSlope_continuous (n := 2) le_rfl one_half_pos.le).tendsto.comp hγ).const_mul 2
  have hh := hs.mul (width_div_profile (n := 2) le_rfl one_half_pos.le le_rfl hγ hx
    ((interior hγ).mono fun _ hk => hk.1.le))
  rw [mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [interior hγ, hx.eventually (eventually_gt_atTop 0)] with k hg hk
  have hp := matchedSlope_pos (n := 2) le_rfl hg.1.le hg.2
  have hu := core_pos (γ k) hk
  have he := exp_pos (-γ k * x k)
  rw [Function.comp_apply, profile_core]
  field_simp
  simpa only [mul_comm, neg_mul, mul_neg] using (width_power (γ k) (x k)).symm

theorem core_inverse (hγ : Tendsto γ atTop (𝓝 (1 / 2))) (hx : Tendsto x atTop atTop) :
    Tendsto (fun k => (core (γ k) (width (x k)))⁻¹) atTop (𝓝 0) := by
  have hh := ((hγ.const_mul 2).const_sub 1).add (core_width hγ hx)
  norm_num at hh
  refine hh.congr' ?_
  filter_upwards [hx.eventually (eventually_gt_atTop 0)] with k hk
  have hc := core_pos (γ k) hk
  field_simp
  apply mul_right_cancel₀ (exp_pos (-γ k * x k)).ne'
  have he := core_displacement (γ k) (x k)
  have hu := width_power (γ k) (x k)
  simp only [neg_mul] at he hu ⊢
  linarith only [he, hu]

theorem area_core (hγ : Tendsto γ atTop (𝓝 (1 / 2))) (hx : Tendsto x atTop atTop) :
    Tendsto (fun k => area (γ k) (width (x k)) π / core (γ k) (width (x k)))
      atTop (𝓝 1) := by
  have h := ((core_inverse hγ hx).const_mul π).const_add 1
  rw [mul_zero, add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [hx.eventually (eventually_gt_atTop 0), interior hγ] with k hk hg
    rw [le_div_iff₀ (core_pos _ hk), one_mul]
    exact (area_bounds hg.1.le (exp_pos _) (width_lt hk).le).1
  filter_upwards [hx.eventually (eventually_gt_atTop 0), interior hγ] with k hk hg
  have hc := core_pos (γ k) hk
  rw [div_le_iff₀ hc, add_mul, one_mul, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
  exact (area_bounds hg.1.le (exp_pos _) (width_lt hk).le).2

theorem area_width (hγ : Tendsto γ atTop (𝓝 (1 / 2))) (hx : Tendsto x atTop atTop) :
    Tendsto (fun k => width (x k) ^ (-2 * γ k + 1) / area (γ k) (width (x k)) π)
      atTop (𝓝 0) := by
  have h := (core_width hγ hx).div (area_core hγ hx) one_ne_zero
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [hx.eventually (eventually_gt_atTop 0)] with k hk
  exact div_div_div_cancel_right₀ (core_pos _ hk).ne' _ _

theorem area_inv (hγ : Tendsto γ atTop (𝓝 (1 / 2))) (hx : Tendsto x atTop atTop) :
    Tendsto (fun k => (area (γ k) (width (x k)) π)⁻¹) atTop (𝓝 0) := by
  have h := (core_inverse hγ hx).div (area_core hγ hx) one_ne_zero
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [hx.eventually (eventually_gt_atTop 0)] with k hk
  rw [Pi.div_apply, ← one_div, ← one_div, div_div_div_cancel_right₀ (core_pos _ hk).ne']

end Thermal.Stability.Rate.Leading.Transition
