/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingEndpoint
public import Thermal.LeadingPositive
public import Thermal.RateDefectModel

@[expose] public section

/-!
# Failure of uniform prediction at small inverse temperature

Along the path β = t⁻² the prediction tends to at least one for each fixed
particle count. The threshold bounds all gaps and has a strictly smaller limit.
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

/-- Strictness follows from the strict logarithm bound at n / (n - 1) > 1. -/
private theorem threshold_zero_lt_one {n : ℕ} (hn : 2 ≤ n) : threshold n 0 < 1 := by
  have hm : 0 < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < n from hn))
  have hr : 1 < n / ((n : ℝ) - 1) := (one_lt_div hm).mpr (sub_lt_self _ one_pos)
  rw [(threshold_at_zero hn).1]
  refine (mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (one_pos.trans hr) hr.ne') hm).trans_eq ?_
  rw [mul_sub, mul_div_cancel₀ _ hm.ne', mul_one, sub_sub_cancel]

/-- At zero the two exceptional counts contribute (n − 1) / n and 1 / 2. -/
private theorem low_weights_limit {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun γ => missing n γ + extra n γ) (𝓝 0)
      (𝓝 (((n : ℝ) - 1) / n + 1 / 2)) := by
  have hm : 0 < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < n from hn))
  have hG : ContinuousAt Gamma 1 :=
    (differentiableAt_Gamma fun k => ne_of_gt
      ((neg_nonpos.mpr (Nat.cast_nonneg k)).trans_lt one_pos)).continuousAt
  have h {f : ℝ → ℝ} (hf : ContinuousAt f 0) (he : f 0 = 1) :
      ContinuousAt (fun x => Gamma (f x)) 0 := hG.comp_of_eq hf he
  have hc : ContinuousAt (fun γ => missing n γ + extra n γ) 0 := by
    unfold missing extra
    dsimp only
    refine ContinuousAt.add (ContinuousAt.mul ?_ ?_) ?_
    · exact (continuousAt_const.rpow (by fun_prop) (Or.inl hm.ne')).div_const _
    · refine ContinuousAt.div (g := fun γ : ℝ =>
          Gamma (1 + γ) * Gamma (1 - γ) * Gamma (1 + ((n : ℝ) - 1 - 1) * γ))
        (ContinuousAt.mul ?_ ?_) (ContinuousAt.mul (ContinuousAt.mul ?_ ?_) ?_) (by simp)
      all_goals exact h (by fun_prop) (by simp)
    exact ContinuousAt.div (g := fun γ : ℝ => 2 * cos (π * γ))
      (continuousAt_const_rpow hm.ne') (by fun_prop) (by norm_num)
  simpa [missing, extra] using hc.tendsto

/-- Half the inverse temperature on the test path tends to zero. -/
private theorem inverse_square_zero :
    Tendsto (fun t : ℝ => 1 / (2 * t ^ 2)) atTop (𝓝 0) :=
  ((tendsto_pow_atTop (n := 2) (by decide)).const_mul_atTop two_pos).const_div_atTop 1

/-- The full shift stays bounded, hence γ times the shifted cutoff tends to zero. -/
private theorem prediction_small_limit {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun t : ℝ => prediction n (1 / (2 * t ^ 2)) t)
      atTop (𝓝 (((n : ℝ) - 1) / n + 1 / 2)) := by
  let γ := fun t : ℝ => 1 / (2 * t ^ 2)
  have hγ : Tendsto γ atTop (𝓝 0) := inverse_square_zero
  have hoff := (offset_continuousAt n (le_refl 0)).tendsto.comp hγ
  have hx : Tendsto (fun t => t - offset n (γ t)) atTop atTop := by
    simpa only [id_eq, Function.comp_def, sub_eq_add_neg] using tendsto_id.atTop_add hoff.neg
  have hprod : Tendsto (fun t => γ t * t) atTop (𝓝 0) := by
    refine ((tendsto_id.const_mul_atTop two_pos).const_div_atTop 1).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp only [id_eq, γ]
    field_simp
  have he : Tendsto (fun t => exp (-γ t * (t - offset n (γ t)))) atTop (𝓝 1) := by
    have h := (hprod.sub (hγ.mul hoff)).neg
    simpa only [Function.comp_def, ← mul_sub, neg_mul, zero_mul, sub_zero, neg_zero, exp_zero]
      using continuous_exp.continuousAt.tendsto.comp h
  have h := ((low_weights_limit hn).comp hγ).mul (he.sub (width_zero.comp hx))
  rw [sub_zero, mul_one] at h
  refine h.congr' ?_
  filter_upwards [hγ.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
  change _ = prediction n (γ t) t
  rw [prediction, profile, ite_eq_left ht]
  rfl

/-- The matched prediction fails at inverse temperature t to the minus two. -/
theorem small_temperature_parameter (ν : Measure Circle) [ν.IsHaarMeasure]
    (hν : ν.real univ = 2 * π) (n : ℕ) (hn : 2 ≤ n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ t : ℝ in atTop,
      let γ := 1 / (2 * t ^ 2)
      γ ∈ Ioo (0 : ℝ) 1 ∧ 0 < prediction n γ t ∧
        sSup (gaps ν n γ t) < (1 - ε) * prediction n γ t := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 1 ≤ ((n : ℝ) - 1) / n + 1 / 2 := by
    rw [← sub_le_iff_le_add, le_div_iff₀ (by linarith : (0 : ℝ) < n)]
    linarith
  obtain ⟨c, hc, hc'⟩ := exists_between (threshold_zero_lt_one hn)
  have hsep := hc.trans_le (le_mul_of_one_le_right ((threshold_at_zero hn).2.trans hc).le hp)
  have hlim := (threshold_continuousAt n (le_refl 0)).tendsto.comp inverse_square_zero
  have hpred := prediction_small_limit hn
  refine ⟨1 - c, sub_pos.mpr hc', ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), inverse_square_zero.eventually_lt_const zero_lt_one,
    hpred.eventually_const_lt (zero_lt_one.trans_le hp),
    hlim.eventually_lt (hpred.const_mul c) hsep] with t ht hg hpos hlt
  have hγ : 0 < 1 / (2 * t ^ 2) := by positivity
  refine ⟨⟨hγ, hg⟩, hpos, ?_⟩
  rw [sub_sub_cancel]
  exact (sup_le_threshold hν hn hγ hg t).trans_lt hlt

end Thermal.Stability.Rate.Leading
