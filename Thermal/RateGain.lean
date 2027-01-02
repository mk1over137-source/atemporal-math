/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateControl

@[expose] public section

/-!
# From a single surplus estimate to the lower trials

Use only the lower bound for available mass. Interpolation retains the
same core and spends exactly the proposed positive increment.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Topology

variable {m : ℕ} {γ x c : ℝ} {a : ℂ} {ν : Measure Circle}

/-- A witness to excess above the actual retained mass. -/
def aboveCore (ν : Measure Circle) (m : ℕ) (γ : ℝ) (ha : ‖a‖ < 1) (u : ℝ) : Prop :=
  (∫ y, coreSum m ha γ y ∂Measure.pi (fun _ => ν)) + u ≤ supply ν m γ a

/-- A uniform positive coefficient at all sufficiently large depths. -/
def surplus (ν : Measure Circle) (m : ℕ) (γ : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in atTop, ∃ (a : ℂ) (ha : ‖a‖ < 1), 1 - a.re ≤ width x ∧
    aboveCore ν m γ ha (exp (-threshold (m + 1) γ) * (c * scale γ x))

theorem width_zero : Tendsto width atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => x / 2) atTop atTop := tendsto_id.atTop_div_const two_pos
  unfold width
  simpa only [Function.comp_def, neg_div] using tendsto_exp_neg_atTop_nhds_zero.comp h

theorem width_small (C : ℝ) {u : ℝ} (hu : 0 < u) : ∀ᶠ x in atTop, C * width x < u := by
  have h := width_zero.const_mul C
  rw [mul_zero] at h
  exact h.eventually_lt_const hu

variable [ν.IsHaarMeasure] (hν : ν.real Set.univ = 2 * π)

include hν

theorem rawTrial_of_surplus (hm : 0 < m) (hγ : 0 < γ) (hg : γ ≤ 1 / 2)
    (hc : 0 ≤ c) (hx : 0 ≤ x) (hsmall : capCost m * width x ≤ 1 / 2)
    (ha : ‖a‖ < 1) (hd : 1 - a.re ≤ width x)
    (he : aboveCore ν m γ ha (exp (-threshold (m + 1) γ) * (c * scale γ x))) :
    rawTrial ν (m + 1) γ c (surplusCost m c) x := by
  have hg' : γ ≤ 1 := by linarith
  have hs := (scale_positive γ hx).le
  have hp : 0 ≤ width x := (exp_pos _).le
  obtain ⟨W, hM, hW, _, hb, hw, hz⟩ := select_above_core hν m ha hγ.le hg'
    (mul_nonneg (exp_pos _).le (mul_nonneg hc hs)) he
  have hb' := (coreSum_mass hν m ha hγ.le).1
  have hk : 0 ≤ capCost m := zero_le_two.trans (capCost_two m)
  have hl := le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hd hk) 1) (exp_pos _).le) hb'
  obtain ⟨hZ, hα, hr, gain⟩ := surplus_bounds m γ hc hs hp hsmall hl
  have hd' : 1 - ‖a‖ ≤ width x := (sub_le_sub_left (Complex.re_le_norm _) _).trans hd
  refine rawTrial_of_joint hν hm hγ hg' ha hd' (surplusCost_pos m hc).le hM hW hw hz hZ
    (V := fun i => coreBranch i ha γ) (fun i => coreBranch_measurable i ha hγ.le)
    (fun i => coreBranch_nonneg i ha γ) hb (branchCoeff_pos m γ).le hα
    (fun i => ae_of_all _ (coreBranch_le i ha γ)) ?_ ?_
  · rw [← coreSum_integral m ha hγ.le]
    exact hr
  · rw [loss, ite_eq_left hg]
    exact gain

theorem rawTrials_of_surplus (hm : 0 < m) (hγ : 0 < γ) (hg : γ ≤ 1 / 2)
    (h : surplus ν m γ) : rawTrials ν (m + 1) γ := by
  obtain ⟨c, hc, he⟩ := h
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (he.and ((eventually_ge_atTop 0).and (width_small (capCost m) one_half_pos)))
  refine ⟨c, _, T, hc, surplusCost_pos m hc.le, ?_⟩
  intro x hx
  obtain ⟨⟨a, ha, hd, hs⟩, hx', hp⟩ := hT x hx
  exact rawTrial_of_surplus hν hm hγ hg hc.le hx' hp.le ha hd hs

theorem trials_of_surplus (hm : 0 < m) (hγ : 0 < γ) (hg : γ ≤ 1 / 2)
    (h : surplus ν m γ) : trials ν (m + 1) γ :=
  trials_of_rawTrials (Nat.succ_pos m) hγ (rawTrials_of_surplus hν hm hγ hg h)

theorem sharpOrder_of_alongEvents_surplus (hm : 0 < m) (hγ : 0 < γ) (hg : γ ≤ 1 / 2)
    (events : alongEvents ν (m + 1) γ) (h : surplus ν m γ) : sharpOrder ν (m + 1) γ :=
  sharpOrder_of_alongEvents_trials hν (Nat.succ_pos m) hγ (by linarith) events
    (trials_of_surplus hν hm hγ hg h)

end Thermal.Stability.Rate
