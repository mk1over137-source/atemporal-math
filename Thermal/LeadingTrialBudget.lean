/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTrialCore

@[expose] public section

/-!
# Controlling the normalization errors along moving parameters
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} {n m : ℕ} {g δ r c η : ℝ} {γ x : ℕ → ℝ}

private theorem log_surplus {z p u : ℝ} (hz : 0 ≤ z) (h : z = c * p + u)
    (he : z ^ 2 ≤ (c - r) * p) :
    r * p ≤ log (1 + z) - u := by
  have ht : 0 < 1 + z := by positivity
  have hl : z - z ^ 2 ≤ 1 - (1 + z)⁻¹ := by
    field_simp
    linarith only [show 0 ≤ z ^ 3 by positivity]
  linarith only [h, he, hl, one_sub_inv_le_log_of_pos ht]

private theorem width_ratio (hn : 2 ≤ n) (hg : 0 < g) (hg' : g < 1)
    (hγ : Tendsto γ atTop (𝓝 g)) (hx : Tendsto x atTop atTop) :
    ∃ L, Tendsto (fun k => width (x k) / profile n (γ k) (x k)) atTop (𝓝 L) := by
  rcases le_or_gt g (1 / 2) with hl | hl
  · exact ⟨0, width_div_profile hn hg.le hl hγ hx
      ((hγ.eventually_const_lt hg).mono fun _ hk => hk.le)⟩
  have h := (profile_div_width n hl hγ hx).inv₀ (belt_pos hn hl hg').ne'
  exact ⟨_, by simpa only [inv_div] using h⟩

private theorem surplus_square (hn : 2 ≤ n) (hg : 0 < g) (hg' : g < 1)
    (hγ : Tendsto γ atTop (𝓝 g)) (hx : Tendsto x atTop atTop) (hr : r < c) (C : ℝ) :
    ∀ᶠ k in atTop, (c * profile n (γ k) (x k) + C * width (x k)) ^ 2 ≤
      (c - r) * profile n (γ k) (x k) := by
  obtain ⟨L, hL⟩ := width_ratio hn hg hg' hγ hx
  have hp := profile_decay hn hg hg' hγ hx
  have hu := (hp.const_mul c).add ((width_zero.comp hx).const_mul C)
  have ht := hu.mul ((hL.const_mul C).const_add c)
  rw [mul_zero, mul_zero, add_zero, zero_mul] at ht
  filter_upwards [ht.eventually_lt_const (sub_pos.mpr hr), hγ.eventually_const_lt hg,
    hγ.eventually_lt_const hg', hx.eventually (eventually_gt_atTop 0)] with k hk hl hh hx'
  have hpos := profile_pos hn hl.le hh hx'
  rw [← div_le_iff₀ hpos, sq, mul_div_assoc, add_div, mul_div_cancel_right₀ _ hpos.ne',
    mul_div_assoc]
  exact hk.le

theorem trial_error_zero [IsFiniteMeasure ν] (hm : 0 < m) (hg : 0 < g) (hg' : g < 1)
    (hγ : Tendsto γ atTop (𝓝 g)) (hx : Tendsto x atTop atTop) (hδ : 0 < δ)
    (c C : ℝ) :
    Tendsto (fun k => 2 * ((m + 1 : ℕ) : ℝ) *
      (coreSlack ν m (x k) δ + (c * profile (m + 1) (γ k) (x k) + C * width (x k))) *
        x k) atTop (𝓝 0) := by
  have hp := profile_mul_decay (show 2 ≤ m + 1 by omega) hg hg' hγ hx
  have hu := (hp.const_mul c).add ((width_mul_zero.comp hx).const_mul C)
  have ht := (((coreSlack_mul_zero ν m hδ).comp hx).add hu).const_mul
    (2 * ((m + 1 : ℕ) : ℝ))
  simp only [mul_zero, add_zero] at ht
  refine ht.congr fun k => ?_
  dsimp only [Function.comp_apply]
  ring

/-- This budget includes the first-order price of normalizing the trial intensity. -/
def trialCost (ν : Measure Circle) (m : ℕ) (γ : ℝ) (s : Circle → ℝ) : ℝ :=
  (1 - γ) * ((∫ u, s u ∂ν) - ((m + 1 : ℕ) : ℝ))

/-- Input for a fixed aperture, independent of the scale of the dominant event. -/
structure TrialBudget (ν : Measure Circle) (m : ℕ) (γ x δ c C : ℝ)
    (E : Set (Fin (m + 1) → Circle)) (s : Circle → ℝ) : Prop where
  tilt : tiltBounds (balancedPool m x) s
  nn : 0 ≤ trialCost ν m γ s
  bound : trialCost ν m γ s ≤ C * width x
  mass : coreSlack ν m x δ + (c * profile (m + 1) γ x + trialCost ν m γ s) ≤
    ∫ y in E, balancedW ν m γ x s y ∂configBase ν (m + 1)

theorem trials_of_budget [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π) (hm : 0 < m)
    (hg : 0 < g) (hg' : g < 1) (hγ : Tendsto γ atTop (𝓝 g)) (hx : Tendsto x atTop atTop)
    (hη : 0 < η) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hc₀ : 0 < c) (hc₁ : 1 - η < c) {C : ℝ} {E : Set (Fin (m + 1) → Circle)}
    (hE : MeasurableSet E) (hd : ∀ i y, y ∈ narrowCap δ i → y ∉ E)
    (hu : ∀ᶠ k in atTop, ∃ s, TrialBudget ν m (γ k) (x k) δ c C E s) :
    ∀ᶠ k in atTop, trialAt ν (m + 1) (γ k) (x k) η := by
  obtain ⟨r, hr, hr'⟩ := exists_between (max_lt hc₀ hc₁)
  have hn : 2 ≤ m + 1 := by omega
  refine centred_trials_of_errors hν hm hg hg' hγ hx hη
    (trial_error_zero (ν := ν) hm hg hg' hγ hx hδ c C)
    ((le_max_right _ _).trans hr.le) ?_
  filter_upwards [hu, surplus_square hn hg hg' hγ hx hr' C, hγ.eventually_const_lt hg,
    hγ.eventually_lt_const hg', hx.eventually (eventually_gt_atTop 0),
    (width_zero.comp hx).eventually_lt_const one_half_pos] with k hk hs hl hh hx' hw
  obtain ⟨s, d⟩ := hk
  obtain ⟨B, db⟩ := narrowCore_exists hν hx'.le hw.le hl.le hh.le hδ' hd
  have hz := add_nonneg (mul_nonneg hc₀.le (profile_pos hn hl.le hh hx').le) d.nn
  have hu' := add_le_add_right d.bound (c * profile (m + 1) (γ k) (x k))
  have he := (pow_le_pow_left₀ hz hu' 2).trans hs
  obtain ⟨P, ρ, law, hm, hd⟩ := db.beforeCentre_of_mass hν hx'.le hl hh.le d.tilt hE hz
    d.mass (log_surplus hz rfl he)
  exact ⟨P, ρ, law, hm.trans (mul_le_mul_of_nonneg_left (add_le_add_right hu' _) (by positivity)),
    hd⟩

end Thermal.Stability.Rate.Leading
