/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTrialBudget

@[expose] public section

/-!
# Lower trials below and at the moving transition
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} {m : ℕ} {g c η : ℝ}
  {γ x : ℕ → ℝ}

private theorem cap_budget_mass [IsFiniteMeasure ν] (hm : 0 < m) (hg : 0 < g) (hg' : g ≤ 1 / 2)
    (hγ : Tendsto γ atTop (𝓝 g)) (hx : Tendsto x atTop atTop)
    (cap : capLimit ν m) (hc : c < 1) :
    ∀ᶠ k in atTop, coreSlack ν m (x k) 1 + c * profile (m + 1) (γ k) (x k) ≤
      capMass ν m (γ k) (x k) 1 (balancedPool m (x k)) := by
  have hn : 2 ≤ m + 1 := by omega
  have hl := hγ.eventually_const_lt hg
  have hh := hγ.eventually_lt_const (show g < 1 by linarith only [hg'])
  have hd := width_div_profile hn hg.le hg' hγ hx (hl.mono fun _ h => h.le)
  have h := (hd.const_mul (beltBound ν m 1 + capRemainder ν m 1)).add_const c
  rw [mul_zero, zero_add] at h
  have hm' := cap γ x (fun _ => 1) g hg hg' hγ hx
    (Eventually.of_forall fun _ => by constructor <;> norm_num)
  filter_upwards [h.eventually_lt hm' hc, hx.eventually (eventually_gt_atTop 0),
    (width_zero.comp hx).eventually_lt_const one_half_pos, hl, hh] with k he hx' hw hl' hh'
  have hp := profile_pos hn hl'.le hh' hx'
  refine le_trans (add_le_add_left (coreSlack_bound m hx'.le hw.le one_pos) _) ?_
  rw [← div_le_div_iff_of_pos_right hp, add_div, mul_div_cancel_right₀ _ hp.ne', mul_div_assoc]
  exact he.le

theorem trials_below [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π) (hm : 0 < m) (hg : 0 < g)
    (hg' : g ≤ 1 / 2) (hγ : Tendsto γ atTop (𝓝 g)) (hx : Tendsto x atTop atTop)
    (hη : 0 < η) (cap : capLimit ν m) :
    ∀ᶠ k in atTop, trialAt ν (m + 1) (γ k) (x k) η := by
  obtain ⟨c, hc₀, hc₁⟩ := exists_between (max_lt one_pos (sub_lt_self 1 hη))
  have hu : g < 1 := by linarith only [hg']
  refine trials_of_budget hν hm hg hu hγ hx hη one_pos le_rfl
    (lt_of_le_of_lt (le_max_left _ _) hc₀) (lt_of_le_of_lt (le_max_right _ _) hc₀)
    (C := 0) (measurable_badCount _ (measurableSet_ball (x := 1) (ε := 1)))
    (fun _ _ hy => narrowCap_off_count le_rfl hy) ?_
  filter_upwards [cap_budget_mass hm hg hg' hγ hx cap hc₁,
    hx.eventually (eventually_ge_atTop 0)] with k hk hx'
  have hcost : trialCost ν m (γ k) (balancedPool m (x k)) = 0 := by
    rw [trialCost, balancedPool_mass hν m hx', sub_self, mul_zero]
  refine ⟨balancedPool m (x k), ?_, hcost.ge, by rw [hcost, zero_mul], ?_⟩
  · exact tiltBounds.self _ (balancedPool_continuous m hx').measurable
  rw [hcost, add_zero]
  exact hk

end Thermal.Stability.Rate.Leading
