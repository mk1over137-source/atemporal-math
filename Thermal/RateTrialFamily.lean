/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSecondFamily

@[expose] public section

/-!
# Both reference probabilities are retained in full

Recovering the original-frame entropy requires only these two
subdensities and separation. No entropy expansion is needed.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {m : ℕ} {a b : ℂ} {γ x : ℝ} {ν : Measure Circle} [ν.IsHaarMeasure]
  (hν : ν.real Set.univ = 2 * π)

include hν

theorem pool_retains (hm : 1 ≤ m) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    retains ν (pool m a b) a b 1 ((2 * π)⁻¹) := by
  have hi {c : ℂ} (hc : ‖c‖ < 1) :=
    Integrable.of_integral_ne_zero ((poissonP_mass ν hν hc).trans_ne one_ne_zero)
  have hg : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨poissonP a, poissonP b, (poissonP_continuous ha).measurable,
    (poissonP_continuous hb).measurable, hi ha, hi hb, ae_of_all _ fun z => ?_,
    ae_of_all _ fun _ => le_rfl, ae_of_all _ fun _ => le_rfl,
    (poissonP_mass ν hν ha).ge, (poissonP_mass ν hν hb).ge⟩
  rw [pool_eq]
  exact ⟨(poissonP_pos ha z).le, (poissonP_pos hb z).le,
    add_le_add le_rfl (le_mul_of_one_le_left (poissonP_pos hb z).le hg)⟩

theorem rawTrials_above_half (hm : 1 ≤ m) (hγ : 1 / 2 < γ) (hg : γ < 1) :
    rawTrials ν (m + 1) γ := by
  have h0 : 0 ≤ γ := by linarith
  obtain ⟨T, ht⟩ := eventually_atTop.mp (mixture_gap hν hm h0 hg)
  refine ⟨(1 - γ) / 16, (2 * π)⁻¹, max T 0, by linarith, by positivity, ?_⟩
  intro x hx
  obtain ⟨hu, hx⟩ := max_le_iff.mp hx
  have ha := poleAt_internal hx
  have hb : ‖-poleAt x‖ < 1 := by rwa [norm_neg]
  refine ⟨_, _, _, _, 1, joint_average_data hν m ha hb h0, ha, hb, .inl ⟨rfl, ?_⟩,
    zero_le_one, le_rfl, ?_, pool_retains hν hm ha hb, ?_⟩
  · rw [poleAt_norm hx, sub_sub_cancel]
  · rw [sub_self]
    exact mul_nonneg (by positivity) (scale_positive γ hx).le
  · rw [scale, ite_eq_right (not_lt.mpr hγ.le), ite_eq_right hγ.ne', loss,
      ite_eq_right (not_le.mpr hγ), mul_zero, sub_zero, add_comm]
    exact (add_le_add (ht x hu hb) le_rfl).trans (add_one_le_exp _)

theorem trials_above_half (hm : 1 ≤ m) (hγ : 1 / 2 < γ) (hg : γ < 1) :
    trials ν (m + 1) γ :=
  trials_of_rawTrials (Nat.succ_pos m) (by linarith) (rawTrials_above_half hν hm hγ hg)

end Thermal.Stability.Rate
