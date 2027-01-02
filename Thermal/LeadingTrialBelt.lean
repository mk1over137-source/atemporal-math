/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTrialTilt

@[expose] public section

/-!
# Single-belt mass and the first-order normalization cost
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} {m : ℕ} {g δ ε c : ℝ}

private theorem belt_budget_mass [ν.IsHaarMeasure] {γ x : ℝ} (hν : ν.real univ = 2 * π)
    (hx : 0 ≤ x) (hw : width x ≤ 1 / 2) (hγ : 1 / 2 ≤ γ) (hg : γ ≤ 1) (hδ : 0 < δ)
    (hc : capRemainder ν m δ ≤ ε)
    (hp : c * (profile (m + 1) γ x / width x) ≤ belt (m + 1) g - 3 * ε)
    (hs : |γ * trialIncrease ν m γ x δ / width x - belt (m + 1) g| ≤ ε)
    (ht : -ε ≤ ((∫ y in beltE m δ, balancedW ν m γ x (trialTilt m γ x δ) y
      ∂configBase ν (m + 1)) - beltMass ν m γ x δ (trialTilt m γ x δ)) / width x) :
    TrialBudget ν m γ x δ c (4 * beltBound ν m δ) (beltE m δ) (trialTilt m γ x δ) := by
  have hd : 0 < width x := exp_pos _
  have hh := trialIncrease_bound (ν := ν) m hx hw hγ hg hδ
  refine ⟨trialTilt_bounds m hx hγ hg δ, ?_, ?_, ?_⟩
  · rw [trialTilt_cost hν m hx hγ hg δ]
    exact mul_nonneg (sub_nonneg.mpr hg) hh.1
  · rw [trialTilt_cost hν m hx hγ hg δ]
    exact le_trans (mul_le_of_le_one_left hh.1
      (sub_le_self _ (one_half_pos.trans_le hγ).le)) hh.2
  have hγ' := (le_div_iff₀ hd).mp (show belt (m + 1) g - ε ≤
      γ * trialIncrease ν m γ x δ / width x by linarith only [(abs_le.mp hs).1])
  rw [← mul_div_assoc, div_le_iff₀ hd] at hp
  rw [trialTilt_beltMass ν m hx hγ hg δ, trialTilt_belt m hx hγ hg δ,
    le_div_iff₀ hd] at ht
  rw [coreSlack, trialTilt_cost hν m hx hγ hg δ]
  linarith only [hγ', hp, ht, mul_le_mul_of_nonneg_right hc hd.le]

variable {γ x : ℕ → ℝ}

theorem trialTilt_convergence (ν : Measure Circle) [IsFiniteMeasure ν]
    (m : ℕ) (hg : 1 / 2 < g) (hg' : g < 1)
    (hγ : Tendsto γ atTop (𝓝 g)) (hx : Tendsto x atTop atTop) (hδ : 0 < δ) :
    Tendsto (fun k => ∫ z, |trialTilt m (γ k) (x k) δ z - balancedPool m (x k) z| ∂ν)
      atTop (𝓝 0) := by
  have hh := (width_zero.comp hx).const_mul (4 * beltBound ν m δ)
  rw [mul_zero] at hh
  refine squeeze_zero' (Eventually.of_forall fun k => integral_nonneg fun z => abs_nonneg _) ?_ hh
  filter_upwards [hγ.eventually_const_lt hg, hγ.eventually_lt_const hg',
    hx.eventually (eventually_ge_atTop 0),
    (width_zero.comp hx).eventually_lt_const one_half_pos] with k hl hu hx' hw
  rw [trialTilt_error ν m hx' hl.le hu.le δ]
  exact (trialIncrease_bound m hx' hw.le hl.le hu.le hδ).2

theorem trialTilt_transfer [IsFiniteMeasure ν] (m : ℕ) (hg : 1 / 2 < g) (hg' : g < 1)
    (hγ : Tendsto γ atTop (𝓝 g)) (hx : Tendsto x atTop atTop) (hδ : 0 < δ)
    (hδ' : δ < 1 / 4) (transfer : beltTransfer ν m) :
    Tendsto (fun k =>
      ((∫ y in beltE m δ, balancedW ν m (γ k) (x k) (trialTilt m (γ k) (x k) δ) y
        ∂configBase ν (m + 1)) - beltMass ν m (γ k) (x k) δ (trialTilt m (γ k) (x k) δ)) /
        width (x k)) atTop (𝓝 0) := by
  apply transfer γ x g δ (fun k => trialTilt m (γ k) (x k) δ) hg hg' hδ hδ' hγ hx
    _ (trialTilt_convergence ν m hg hg' hγ hx hδ)
  · refine ⟨4 * beltBound ν m δ, ?_⟩
    filter_upwards [hγ.eventually_const_lt hg, hγ.eventually_lt_const hg',
      hx.eventually (eventually_ge_atTop 0),
      (width_zero.comp hx).eventually_lt_const one_half_pos] with k hl hu hx' hw
    exact trialTilt_belt_bound m hx' hw.le hl.le hu.le hδ
  filter_upwards [hγ.eventually_const_lt hg, hγ.eventually_lt_const hg',
    hx.eventually (eventually_ge_atTop 0)] with k hl hu hx'
  have h := trialTilt_bounds m hx' hl.le hu.le δ
  exact ⟨h.1, fun z => (balancedPool_pos m hx' z).le.trans (h.2.1 z),
    trialTilt_int m hx' hl.le hu.le δ⟩

theorem trials_above [ν.IsHaarMeasure] {η : ℝ} (hν : ν.real univ = 2 * π) (hm : 0 < m) (hg : 1 / 2 < g)
    (hg' : g < 1) (hγ : Tendsto γ atTop (𝓝 g)) (hx : Tendsto x atTop atTop)
    (hη : 0 < η) (beltAsymptotic : beltLimit ν m)
    (transfer : beltTransfer ν m) :
    ∀ᶠ k in atTop, trialAt ν (m + 1) (γ k) (x k) η := by
  obtain ⟨c, hc₀, hc₁⟩ := exists_between (max_lt one_pos (sub_lt_self 1 hη))
  have hb := belt_pos (show 2 ≤ m + 1 by omega) hg hg'
  let ε := (belt (m + 1) g - c * belt (m + 1) g) / 4
  have he : 0 < ε := div_pos (sub_pos.mpr (mul_lt_of_lt_one_left hb hc₁)) (by norm_num)
  have hs : c * belt (m + 1) g < belt (m + 1) g - 3 * ε := by
    unfold ε at he ⊢
    linarith only [he]
  have hu : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 (1 / 4) := Ioo_mem_nhdsGT (by norm_num)
  have : NullSingletonClass ν := Weighted.haar_nullSingleton ν
  obtain ⟨δ, ⟨hd, hd'⟩, hr, h⟩ := (hu.and (((capRemainder_zero ν m).eventually_lt_const he).and
    (beltAsymptotic γ x g hg hg' hγ hx ε he))).exists
  have ht := trialTilt_transfer m hg hg' hγ hx hd hd' transfer
  have hp := (profile_div_width (m + 1) hg hγ hx).const_mul c
  refine trials_of_budget hν hm (one_half_pos.trans hg) hg' hγ hx hη hd
    (hd'.le.trans (by norm_num)) (lt_of_le_of_lt (le_max_left _ _) hc₀)
    (lt_of_le_of_lt (le_max_right _ _) hc₀) (C := 4 * beltBound ν m δ)
    (trialBelt_meas m δ) (fun _ _ hy => narrowCap_off_belt hy) ?_
  filter_upwards [h, ht.eventually_const_lt (neg_neg_of_pos he), hp.eventually_lt_const hs,
    hγ.eventually_const_lt hg, hγ.eventually_lt_const hg', hx.eventually (eventually_ge_atTop 0),
    (width_zero.comp hx).eventually_lt_const one_half_pos] with k hk ht' hp' hl hh hx' hw
  exact ⟨_, belt_budget_mass hν hx' hw.le hl.le hh.le hd hr.le hp'.le hk ht'.le⟩

end Thermal.Stability.Rate.Leading
