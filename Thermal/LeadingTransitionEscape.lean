/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTransitionChart

@[expose] public section

/-!
# Each interior quantile is far outside the depth scale
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Transition

open Cap

variable {x γ : ℕ → ℝ} {d u g ε : ℝ}

theorem phase_pos (g : ℝ) (hd : 0 < d) (hu : u ∈ Ioo (0 : ℝ) 1) : 0 < phase g d u := by
  refine lt_of_le_of_ne (phase_range g hd u).1 fun e => ?_
  have h := phase_area g hd (Ioo_subset_Icc_self hu)
  rw [← e, area, add_zero, intervalIntegral.integral_same] at h
  exact (mul_pos hu.1 (area_pos g hd)).ne h

private theorem tail_bound (hg : 0 ≤ g) (hd : 0 < d) (hu : u ∈ Ioo (0 : ℝ) 1)
    (he : 0 < ε) (ht : ε ≤ phase g d u) :
    1 - u ≤ (π * ε ^ (-2 * g)) * (area g d π)⁻¹ := by
  have hp := phase_range g hd u
  have ht' := add_pos_of_pos_of_nonneg hd hp.1
  have ha := powers_upper ht' (add_le_add_right hp.2 d) hg
  have h₀ := Real.rpow_le_rpow_of_nonpos he (ht.trans (le_add_of_nonneg_left hd.le))
    (by linarith only [hg] : -2 * g ≤ 0)
  have hb := ha.trans (mul_le_mul (by linarith only [hp.1] : d + π - (d + phase g d u) ≤ π)
    h₀ (rpow_nonneg ht'.le _) pi_pos.le)
  have heq := intervalIntegral.integral_add_adjacent_intervals (powers_int g hd ht')
    (powers_int g ht' (add_pos hd pi_pos))
  have hv := phase_area g hd (Ioo_subset_Icc_self hu)
  rw [← div_eq_mul_inv, le_div_iff₀ (area_pos g hd)]
  unfold area at hv ⊢
  linarith only [heq, hv, hb]

theorem phase_zero (hγ : Tendsto γ atTop (𝓝 (1 / 2))) (hx : Tendsto x atTop atTop)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun k => phase (γ k) (width (x k)) u) atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    exact Eventually.of_forall fun k => ha.trans_le (phase_range (γ k) (exp_pos _) u).1
  intro ε he
  have hh := (((tendsto_const_nhds (x := ε)).rpow (hγ.const_mul (-2))
    (Or.inl he.ne')).const_mul π).mul (area_inv hγ hx)
  rw [mul_zero] at hh
  filter_upwards [interior hγ, hh.eventually_lt_const (sub_pos.mpr hu.2)] with k hg hb
  exact lt_of_not_ge fun ht => hb.not_ge (tail_bound hg.1.le (exp_pos _) hu he ht)

private theorem depth_bound (hg : 0 ≤ g) (hd : 0 < d) (hu : u ∈ Ioo (0 : ℝ) 1) :
    d / phase g d u ≤ d ^ (-2 * g + 1) / area g d π / u := by
  have hh := powers_upper hd (le_add_of_nonneg_right (phase_pos g hd hu).le) hg
  rw [add_sub_cancel_left] at hh
  have ht := (phase_area g hd (Ioo_subset_Icc_self hu)).symm.trans_le hh
  rw [div_div, Real.rpow_add_one hd.ne', div_le_div_iff₀
    (phase_pos g hd hu) (mul_pos (area_pos g hd) hu.1)]
  linarith only [mul_le_mul_of_nonneg_left ht hd.le]

theorem depth_zero (hγ : Tendsto γ atTop (𝓝 (1 / 2))) (hx : Tendsto x atTop atTop)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun k => width (x k) / phase (γ k) (width (x k)) u) atTop (𝓝 0) := by
  have h := (area_width hγ hx).div_const u
  rw [zero_div] at h
  refine squeeze_zero' ?_ ?_ h
  · exact Eventually.of_forall fun k =>
      div_nonneg (exp_pos _).le (phase_pos (γ k) (exp_pos _) hu).le
  exact (interior hγ).mono fun _ hg => depth_bound hg.1.le (exp_pos _) hu

end Thermal.Stability.Rate.Leading.Transition
