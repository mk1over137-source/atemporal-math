/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTrialSlope

@[expose] public section

/-!
# Uniform control of the width profile through the transition
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {n : ℕ} {g x : ℝ}

private theorem exp_difference (u v : ℝ) :
    (v - u) * exp u ≤ exp v - exp u := by
  have ht := mul_le_mul_of_nonneg_right (add_one_le_exp (v - u)) (exp_pos u).le
  rw [← exp_add, sub_add_cancel] at ht
  linarith only [ht]

/-- Explicit bounds with no restriction on the temperature displacement
times the log-width coordinate. -/
theorem profile_exponential_bounds (hn : 2 ≤ n) (hg : 0 ≤ g) (hg' : g < 1) (x : ℝ) :
    matchedSlope n g * x * width x ≤
      (1 + max (g - 1 / 2) 0 * x) * profile n g x ∧
    profile n g x ≤ matchedSlope n g * x * exp (-min g (1 / 2) * x) := by
  rw [matchedSlope, profile, width]
  rcases lt_trichotomy g (1 / 2) with hs | he | hs
  · rw [ite_eq_left hs, ite_eq_left hs, min_eq_left hs.le,
      max_eq_right (sub_nonpos.mpr hs.le)]
    have hp := (add_pos (missing_pos hn hg hs) (extra_pos hn hg hs)).le
    constructor
    · linarith only [mul_le_mul_of_nonneg_left (exp_difference (-x / 2) (-g * x)) hp]
    linarith only [mul_le_mul_of_nonneg_left (exp_difference (-g * x) (-x / 2)) hp]
  · subst g
    rw [min_self, sub_self, max_self, show -(1 / 2 : ℝ) * x = -x / 2 by ring]
    simp [mul_assoc]
  rw [ite_eq_right hs.not_gt, ite_eq_right hs.not_gt, ite_eq_right hs.ne',
    ite_eq_right hs.ne', min_eq_right hs.le, max_eq_left (sub_nonneg.mpr hs.le),
    show -(1 / 2 : ℝ) * x = -x / 2 by ring]
  have hp := (belt_pos hn hs hg').le
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (exp_difference (-g * x) (-x / 2)) hp]
  linarith only [mul_le_mul_of_nonneg_left (exp_difference (-x / 2) (-g * x)) hp]

private theorem width_div_bound (hn : 2 ≤ n) (hg : 0 ≤ g) (hg' : g < 1) (hx : 0 < x) :
    width x / profile n g x ≤ (1 / x + max (g - 1 / 2) 0) / matchedSlope n g := by
  rw [div_le_div_iff₀ (profile_pos hn hg hg' hx) (matchedSlope_pos hn hg hg')]
  apply le_of_mul_le_mul_left _ hx
  rw [← mul_assoc x (1 / x + _), mul_add x, mul_one_div_cancel hx.ne']
  linarith only [(profile_exponential_bounds hn hg hg' x).1]

variable {α : Type*} {l : Filter α} {γ t : α → ℝ}

/-- The relative cost of a bounded-width correction vanishes in the entire
lower range, including approaches to the transition from above. -/
theorem width_div_profile (hn : 2 ≤ n) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2)
    (hγ : Tendsto γ l (𝓝 g)) (ht : Tendsto t l atTop)
    (hγ' : ∀ᶠ k in l, 0 ≤ γ k) :
    Tendsto (fun k => width (t k) / profile n (γ k) (t k)) l (𝓝 0) := by
  have h1 : g < 1 := by linarith only [hg']
  have hc := ((matchedSlope_continuous hn hg).tendsto.comp hγ)
  have ha := ((hγ.sub_const (1 / 2)).max (tendsto_const_nhds (x := (0 : ℝ))))
  rw [max_eq_right (sub_nonpos.mpr hg')] at ha
  have hp := (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop ht).add ha).div hc
    (matchedSlope_pos hn hg h1).ne'
  rw [zero_add, zero_div] at hp
  refine squeeze_zero' ?_ ?_ hp
  · filter_upwards [hγ', hγ.eventually_lt_const h1,
      ht.eventually (eventually_gt_atTop 0)] with k hk hu hx
    exact div_nonneg (exp_pos _).le (profile_pos hn hk hu hx).le
  filter_upwards [hγ', hγ.eventually_lt_const h1,
    ht.eventually (eventually_gt_atTop 0)] with k hk hu hx
  exact width_div_bound hn hk hu hx

/-- Above the transition the normalized profile has the finite belt limit. -/
theorem profile_div_width (n : ℕ) (hg : 1 / 2 < g)
    (hγ : Tendsto γ l (𝓝 g)) (ht : Tendsto t l atTop) :
    Tendsto (fun k => profile n (γ k) (t k) / width (t k)) l (𝓝 (belt n g)) := by
  have hc := (belt_continuous n hg).tendsto.comp hγ
  have h := tendsto_exp_atBot.comp
    (Tendsto.neg_mul_atTop (sub_neg.mpr hg) (hγ.const_sub (1 / 2)) ht)
  have hh := hc.mul (h.const_sub 1)
  rw [sub_zero, mul_one] at hh
  refine hh.congr' ?_
  filter_upwards [hγ.eventually_const_lt hg] with k hk
  dsimp only [Function.comp_apply]
  rw [profile, ite_eq_right hk.not_gt, ite_eq_right hk.ne', mul_div_assoc,
    sub_div, width, div_self (exp_pos _).ne', ← exp_sub]
  congr 3
  ring

/-- A factor of the log width is harmless along every interior parameter sequence. -/
theorem profile_mul_decay (hn : 2 ≤ n) (hg : 0 < g) (hg' : g < 1)
    (hγ : Tendsto γ l (𝓝 g)) (ht : Tendsto t l atTop) :
    Tendsto (fun k => profile n (γ k) (t k) * t k) l (𝓝 0) := by
  obtain ⟨a, ha, hu⟩ := exists_between (lt_min hg one_half_pos)
  have hc := (matchedSlope_continuous hn hg.le).tendsto.comp hγ
  have h := hc.mul ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 a ha).comp ht)
  rw [mul_zero] at h
  have hh := hγ.eventually_const_lt (hu.trans_le (min_le_left _ _))
  have hp := hγ.eventually_lt_const hg'
  have hx := ht.eventually (eventually_gt_atTop 0)
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [hh, hp, hx] with k hk hu' hx'
    exact (mul_pos (profile_pos hn (ha.trans hk).le hu' hx') hx').le
  filter_upwards [hh, hp, hx] with k hk hu' hx'
  have hm := le_min hk.le (hu.le.trans (min_le_right _ _))
  have hgk := (ha.trans hk).le
  have hs := matchedSlope_pos hn hgk hu'
  have hb := mul_le_mul_of_nonneg_right (profile_exponential_bounds hn hgk hu' (t k)).2 hx'.le
  refine hb.trans ?_
  dsimp only [Function.comp_apply]
  rw [rpow_two]
  have he := exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hm) hx'.le)
  linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg hs.le (sq_nonneg (t k)))]

theorem profile_decay (hn : 2 ≤ n) (hg : 0 < g) (hg' : g < 1)
    (hγ : Tendsto γ l (𝓝 g)) (ht : Tendsto t l atTop) :
    Tendsto (fun k => profile n (γ k) (t k)) l (𝓝 0) := by
  apply ((profile_mul_decay hn hg hg' hγ ht).div_atTop ht).congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with k hk
  exact mul_div_cancel_right₀ _ hk.ne'

end Thermal.Stability.Rate.Leading
