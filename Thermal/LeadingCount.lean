/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingCountBounds
public import Thermal.LeadingEndpoint
public import Thermal.LeadingPositive

@[expose] public section

/-!
# No common cutoff for unbounded particle counts

For fixed interior half-temperature, both log m plus the offset and
the log width at a fixed cutoff diverge. The first fact forces growth
of the leading coefficient. The second controls the interpolation
factor in the prediction, including the critical linear factor.
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {γ : ℝ}

/-- Both logarithms grow, with positive drift coefficients γ and 1 − γ. -/
private theorem count_drifts (hγ : 0 < γ) (hg : γ < 1) (t : ℝ) :
    Tendsto (fun n : ℕ => log ((n : ℝ) - 1) + offset n γ) atTop atTop ∧
    Tendsto (fun n : ℕ => t - offset n γ) atTop atTop := by
  have hl : Tendsto (fun n : ℕ => log ((n : ℝ) - 1)) atTop atTop := by
    apply tendsto_log_atTop.comp (f := fun n : ℕ => (n : ℝ) - 1)
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop
  constructor
  · refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop
      (γ * log γ - log (Gamma (1 + γ)) - 5) (hl.const_mul_atTop hγ))
    filter_upwards [eventually_ge_atTop 3] with n hn
    linarith only [(offset_count_bounds hn hγ hg.le).1]
  · refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop
      (t + log (Gamma (1 + γ))) (hl.const_mul_atTop (sub_pos.mpr hg)))
    filter_upwards [eventually_ge_atTop 3] with n hn
    linarith only [(offset_count_bounds hn hγ hg.le).2]

/-- One positive contribution already suffices below the transition.
At and above it the same form is an equality. -/
private theorem leading_count_lower (hγ : 0 ≤ γ) (hg : γ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
      c * exp ((log ((n : ℝ) - 1) + offset n γ) * min γ (1 / 2)) ≤ leading n γ := by
  have hm {n : ℕ} (hn : 2 ≤ n) : 0 < (n : ℝ) - 1 :=
    sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  rcases lt_trichotomy γ (1 / 2) with h | h | h
  · refine ⟨extra 2 γ, extra_pos le_rfl hγ h, fun n hn => ?_⟩
    rw [leading, ite_eq_left h, min_eq_left h.le]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (missing_pos hn hγ h).le) (exp_pos _).le)
    rw [extra, extra, show (↑(2 : ℕ) : ℝ) - 1 = 1 by norm_num, one_rpow,
      rpow_def_of_pos (hm hn), add_mul, exp_add, mul_comm (offset n γ)]
    exact le_of_eq (by ring)
  · refine ⟨1 / π, by positivity, fun n hn => ?_⟩
    rw [leading, ite_eq_right (not_lt.mpr h.ge), ite_eq_left h, min_eq_right h.ge,
      sqrt_eq_rpow, rpow_def_of_pos (hm hn), add_mul, exp_add]
    exact le_of_eq (by ring_nf)
  · refine ⟨belt 2 γ, belt_pos le_rfl h hg, fun n hn => ?_⟩
    rw [leading, ite_eq_right h.not_gt, ite_eq_right h.ne', min_eq_right h.le,
      add_mul, exp_add]
    unfold belt
    dsimp only
    rw [show (↑(2 : ℕ) : ℝ) - 1 = 1 by norm_num, sqrt_one,
      sqrt_eq_rpow, rpow_def_of_pos (hm hn)]
    exact le_of_eq (by ring_nf)

/-- At every fixed interior parameter, the leading coefficient grows
without bound as the number of particles tends to infinity. -/
theorem leading_count_tendsto (hγ : 0 < γ) (hg : γ < 1) :
    Tendsto (fun n : ℕ => leading n γ) atTop atTop := by
  obtain ⟨c, hc, h⟩ := leading_count_lower hγ.le hg
  have hl := (count_drifts hγ hg 0).1
  have hp := hl.atTop_mul_const (lt_min hγ (show (0 : ℝ) < 1 / 2 by norm_num))
  refine tendsto_atTop_mono' atTop ?_ ((tendsto_exp_atTop.comp hp).const_mul_atTop hc)
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact h n hn

/-- Isolate the fractional loss from subtracting the faster exponential. -/
private theorem count_exp_difference (a b t k : ℝ) :
    exp (-a * (t - k)) - exp (-b * (t - k)) =
      exp (a * k) * exp (-a * t) * (1 - exp (-((b - a) * (t - k)))) := by
  rw [mul_sub _ 1, mul_one, ← exp_add, ← exp_add]
  ring_nf

/-- Below and above the transition the same fractional loss multiplies
the leading term. The exponent uses the absolute difference of the orders. -/
private theorem prediction_count_factor (n : ℕ) (hne : γ ≠ 1 / 2) (t : ℝ) :
    prediction n γ t = leading n γ * exp (-(min γ (1 / 2)) * t) *
      (1 - exp (-(|γ - 1 / 2| * (t - offset n γ)))) := by
  unfold prediction profile leading width
  rw [show -(t - offset n γ) / 2 = -(1 / 2) * (t - offset n γ) by ring]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [ite_eq_left h, ite_eq_left h, min_eq_left h.le,
      abs_sub_comm, abs_of_pos (sub_pos.mpr h), count_exp_difference]
    ring
  · rw [ite_eq_right h.not_gt, ite_eq_right hne, ite_eq_right h.not_gt, ite_eq_right hne,
      min_eq_right h.le, abs_of_pos (sub_pos.mpr h), count_exp_difference]
    ring_nf

/-- For a fixed real cutoff even the full, subtracted prediction diverges.
The argument does not divide by the critical scale, which can vanish at t = −1. -/
theorem prediction_count_tendsto (hγ : 0 < γ) (hg : γ < 1) (t : ℝ) :
    Tendsto (fun n : ℕ => prediction n γ t) atTop atTop := by
  have hl := leading_count_tendsto hγ hg
  have hx := (count_drifts hγ hg t).2
  by_cases h : γ = 1 / 2
  · refine ((hl.atTop_mul_const (exp_pos (-t / 2))).atTop_mul_atTop₀ hx).congr' ?_
    filter_upwards with n
    rw [prediction, profile, leading, ite_eq_right (not_lt.mpr h.ge), ite_eq_left h,
      ite_eq_right (not_lt.mpr h.ge), ite_eq_left h, width,
      show -(t - offset n γ) / 2 = offset n γ / 2 + -t / 2 by ring, exp_add]
    ring
  · have hp := hx.const_mul_atTop (abs_pos.mpr (sub_ne_zero.mpr h))
    have hr := (tendsto_exp_neg_atTop_nhds_zero.comp hp).const_sub 1
    rw [sub_zero] at hr
    have hc := hl.atTop_mul_const (exp_pos (-(min γ (1 / 2)) * t))
    refine (hc.atTop_mul_pos one_pos hr).congr' ?_
    exact Eventually.of_forall fun n => (prediction_count_factor n h t).symm

/-- The matched prediction itself is too large in the limit of many particles. -/
theorem count_ceiling (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (γ : ℝ) (hγ : 0 < γ) (hg : γ < 1) (t : ℝ) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ 0 < prediction n γ t ∧
      sSup (gaps ν n γ t) < prediction n γ t / 2 := by
  have hp := prediction_count_tendsto hγ hg t
  have hh := hp.atTop_div_const (show (0 : ℝ) < 2 by norm_num)
  filter_upwards [eventually_ge_atTop 2, hp.eventually_gt_atTop 0,
    hh.eventually_gt_atTop (1 - γ - log (Gamma (1 + γ)))] with n hn hpos hlarge
  exact ⟨hn, hpos, (sup_le_threshold hν hn hγ hg t).trans_lt
    ((threshold_count_bound hn hγ hg.le).trans_lt hlarge)⟩

end Thermal.Stability.Rate.Leading
