/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTrialScale
public import Thermal.LeadingTrialCenter
public import Thermal.LeadingCommon
public import Thermal.LeadingGapLimit

@[expose] public section

/-!
# From the tangent estimate to the joint entropy cutoff
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} {n m : ℕ} {g η : ℝ} {γ x e : ℕ → ℝ}

/-- A sharp lower trial at the prescribed logarithmic width, in the centred frame. -/
def trialAt (ν : Measure Circle) (n : ℕ) (γ x η : ℝ) : Prop :=
  ∃ (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ), admissible ν P ρ ∧
    x + offset n γ - η ≤ Stability.joint ν γ P ∧
    (1 - η) * profile n γ x ≤ threshold n γ - deficit ν γ P ρ

/-- Input before centring. The mass error e may depend on the aperture. -/
def beforeCentre (ν : Measure Circle) (m : ℕ) (γ x e r : ℝ) : Prop :=
  ∃ (P : (Fin (m + 1) → Circle) → ℝ) (ρ : Circle → ℝ), CircleData ν P ρ ∧
    (∫ z, |ρ z - balancedPool m x z| ∂ν) ≤ e ∧
    r * profile (m + 1) γ x ≤ threshold (m + 1) γ - deficit ν γ P ρ

/-- The gap is eventually small from above if the joint entropy plus that gap already
reaches the prescribed logarithmic width to a bounded additive error. -/
theorem gap_small_after_centring [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (hn : 2 ≤ n) (hg : 0 < g) (hg' : g < 1) (hγ : Tendsto γ atTop (𝓝 g))
    (hx : Tendsto x atTop atTop) (hη : 0 < η) :
    ∀ᶠ k in atTop, ∀ (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ),
      admissible ν P ρ →
      x k + offset n (γ k) - η ≤ Stability.joint ν (γ k) P +
        (threshold n (γ k) - deficit ν (γ k) P ρ) →
      threshold n (γ k) - deficit ν (γ k) P ρ ≤ η := by
  obtain ⟨T, hT⟩ := fixed_escape hν hn hg hg' (half_pos hη)
  have hn' : 0 < n := by omega
  have h₁ := ((threshold_continuousAt n hg.le).tendsto.comp hγ).eventually_lt_const
    (lt_add_one (threshold n g))
  have h₂ := ((offset_continuousAt n hg.le).tendsto.comp hγ).eventually_const_lt
    (sub_one_lt (offset n g))
  have hc := lt_min hg (sub_pos.mpr hg')
  filter_upwards [keep_slack hν hn' hg hg' hγ hη, h₁, h₂, hγ.eventually_const_lt hg,
    hγ.eventually_lt_const hg', hx.eventually (eventually_ge_atTop
      (T / min g (1 - g) + threshold n g + 2 - offset n g + η))]
    with k hk hs he hl hu ht P ρ d hj
  apply hk P ρ d.1
  apply hT P ρ d
  refine le_trans ?_ (joint_transfer hν hn' d.1 hg hg' hl.le hu.le)
  rw [mul_comm, ← div_le_iff₀ hc]
  dsimp only [Function.comp_apply] at hs he
  linarith only [hs, he, ht, hj]

theorem testCost_nonneg (m : ℕ) {g t : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1) (ht : 0 ≤ t) :
    0 ≤ testCost m g t := by
  have h₁ : 0 ≤ log 65536 := log_nonneg (by norm_num)
  have h₂ : 0 ≤ log 32768 := log_nonneg (by norm_num)
  have h₃ := log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg m) : (1 : ℝ) ≤ m + 1)
  have h₄ := sub_nonneg.mpr hg'
  unfold testCost logPoolCost
  positivity

private theorem vanishing_cost (m : ℕ) (hγ : Tendsto γ atTop (𝓝 g))
    (he : Tendsto e atTop (𝓝 0)) (hex : Tendsto (fun k => e k * x k) atTop (𝓝 0)) :
    Tendsto (fun k => e k * testCost m (γ k) (x k)) atTop (𝓝 0) := by
  have h₁ := hex.add (he.mul_const (log 65536 + log (m + 1 : ℝ) + |log (2 * π)|))
  have h₂ := (hex.add (he.mul_const (log 32768))).const_mul (2 * (m + 1 : ℝ))
  have h := ((hγ.const_sub 1).mul h₁).add (hγ.mul h₂)
  simp only [zero_mul, add_zero, mul_zero] at h
  refine h.congr fun k => ?_
  unfold testCost logPoolCost
  ring

theorem centred_trials_of_errors [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (hm : 0 < m) (hg : 0 < g) (hg' : g < 1) (hγ : Tendsto γ atTop (𝓝 g))
    (hx : Tendsto x atTop atTop) (hη : 0 < η) (hex : Tendsto (fun k => e k * x k) atTop (𝓝 0))
    {r : ℝ} (hr' : 1 - η ≤ r)
    (law : ∀ᶠ k in atTop, beforeCentre ν m (γ k) (x k) (e k) r) :
    ∀ᶠ k in atTop, trialAt ν (m + 1) (γ k) (x k) η := by
  have he : Tendsto e atTop (𝓝 0) := by
    apply (hex.div_atTop hx).congr'
    filter_upwards [hx.eventually (eventually_gt_atTop 0)] with k hk
    exact mul_div_cancel_right₀ _ hk.ne'
  have hn : 2 ≤ m + 1 := by omega
  have hv := (balanced_log_depth.comp hx).add (vanishing_cost m hγ he hex)
  rw [zero_add] at hv
  have hs := gap_small_after_centring hν hn hg hg' hγ hx (half_pos hη)
  filter_upwards [law, hs, hv.eventually_lt_const (half_pos hη),
    he.eventually_lt_const (by positivity : 0 < (m + 1 : ℝ) / 4 + 1 / 8),
    hγ.eventually_const_lt hg, hγ.eventually_lt_const hg',
    hx.eventually (eventually_gt_atTop 0)] with k hk hs' hv' he' hl hu ht
  obtain ⟨P, ρ, d, hρ, h⟩ := hk
  obtain ⟨Q, w, hQ, hD, hK⟩ := centre_trial hν hm ht.le hl.le hu.le d (hρ.trans he'.le)
  have hp := profile_pos hn hl.le hu ht
  have h₁ := mul_le_mul_of_nonneg_right hρ (testCost_nonneg m hl.le hu.le ht.le)
  dsimp only [Function.comp_apply] at hv'
  have hj : x k + offset (m + 1) (γ k) - η / 2 ≤ Stability.joint ν (γ k) Q +
      (threshold (m + 1) (γ k) - deficit ν (γ k) Q w) := by
    linarith only [hv', hK, h₁]
  rw [← hD] at h
  have h₂ := hs' Q w hQ hj
  exact ⟨Q, w, hQ, by linarith only [hj, h₂], (mul_le_mul_of_nonneg_right hr' hp.le).trans h⟩

end Thermal.Stability.Rate.Leading
