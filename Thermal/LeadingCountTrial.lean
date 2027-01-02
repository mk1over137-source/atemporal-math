/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingCount
public import Thermal.LeadingFixed
public import Thermal.LeadingShift

@[expose] public section

/-!
# Obstructions using lower trials alone

Pay a fixed shift to reach the entropy cutoff. The resulting fixed loss in
the leading term does not depend on either the count or the temperature.
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

/-- A single-temperature trial at one tolerance suffices to violate the bound
for every sufficiently large cutoff. No estimate on general competitors is needed. -/
theorem trial_exceeds_scale {ν : Measure Circle} [ν.IsHaarMeasure]
    (hν : ν.real univ = 2 * π) {n : ℕ} (hn : 2 ≤ n)
    {γ C η : ℝ} (hγ : 0 < γ) (hg : γ < 1) (hc : 0 < C) (hη : 0 < η) (hs : η < 1)
    (hl : C < (1 - η) / exp (η / 2) * leading n γ) (lower : realizingTrials ν n γ γ) :
    ∀ᶠ t : ℝ in atTop, C * scale γ t < sSup (gaps ν n γ t) := by
  obtain ⟨X, hX⟩ := lower η hη
  have he := ((tendsto_prediction_div_scale n γ).const_mul
    ((1 - η) / exp (η / 2))).eventually (eventually_gt_nhds hl)
  filter_upwards [he, eventually_ge_atTop 0, eventually_ge_atTop (X + offset n γ),
    eventually_ge_atTop (2 + offset n γ), eventually_ge_atTop (1 / γ + offset n γ)]
    with t ht ht₀ htX ht₂ htγ
  have hx : 2 ≤ t - offset n γ := le_sub_iff_add_le.mpr ht₂
  have hγx : 1 ≤ γ * (t - offset n γ) := by
    rw [mul_comm, ← div_le_iff₀ hγ]
    exact le_sub_iff_add_le.mpr htγ
  obtain ⟨P, ρ, hd, hk, hw⟩ := hX γ ⟨le_rfl, le_rfl⟩ (t - offset n γ + η)
    ((le_sub_iff_add_le.mpr htX).trans (le_add_of_nonneg_right hη.le))
  have hu := (profile_shift hn hg hx hγx (le_add_of_nonneg_right hη.le)).2
  rw [add_sub_cancel_left] at hu
  have hv := mul_le_mul_of_nonneg_left hu (div_pos (sub_pos.mpr hs) (exp_pos (η / 2))).le
  rw [← mul_assoc, div_mul_cancel₀ _ (exp_pos _).ne'] at hv
  rw [← mul_div_assoc] at ht
  have hp := scale_positive γ ht₀
  have hi := ((lt_div_iff₀ hp).mp ht).trans_le (hv.trans hw)
  exact hi.trans_le (le_csSup (gaps_bounded hν (by omega) hγ hg t)
    ⟨P, ρ, hd, by linarith only [hk], (mul_pos hc hp).trans hi, rfl⟩)

/-- Choose the count before seeing the proposed starting cutoff. -/
theorem count_obstruction_of_trials (ν : Measure Circle) [ν.IsHaarMeasure]
    (hν : ν.real univ = 2 * π) (γ : ℝ) (hγ : 0 < γ) (hg : γ < 1)
    (C : ℝ) (hc : 0 < C) (lower : ∀ n : ℕ, 2 ≤ n → realizingTrials ν n γ γ) :
    ∃ n : ℕ, 2 ≤ n ∧ ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧ C * scale γ t < sSup (gaps ν n γ t) := by
  let η : ℝ := 1 / 2
  have hη : 0 < η := by norm_num [η]
  have hs : η < 1 := by norm_num [η]
  have he := (leading_count_tendsto hγ hg).const_mul_atTop (div_pos (sub_pos.mpr hs)
    (exp_pos (η / 2)))
  obtain ⟨n, hn, hl⟩ := ((eventually_ge_atTop 2).and (he.eventually (eventually_gt_atTop C))).exists
  have ht := trial_exceeds_scale hν hn hγ hg hc hη hs hl (lower n hn)
  exact ⟨n, hn, fun T => ((eventually_ge_atTop T).and ht).exists⟩

end Thermal.Stability.Rate.Leading
