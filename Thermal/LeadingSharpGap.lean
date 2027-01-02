/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingCutPrice
public import Thermal.LeadingNarrowCost

@[expose] public section

/-!
# Cancellation of both omitted masses in the two-cap calculation
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ}
  {g c L C : ℝ} {γ : ℕ → ℝ} {w : ℕ → Window m}

theorem Track.sharp_gap (a : Track ν γ w g c L C) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, (w j).gap ν (γ j) ≤ (1 + ε) * budget γ w j := by
  let r := ε / 4
  have hr : 0 < r := by unfold r; positivity
  have hx := narrow_cost a.mass a.hm a.hg a.hl a.param a.depth a.sel a.hC a.small r hr
  have ha := a.excluded_le hr
  have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 (1 / 2) := Ioo_mem_nhdsGT one_half_pos
  obtain ⟨δ, hd, hc, hu⟩ := (hδ.and (hx.and ha)).exists
  obtain ⟨u, h⟩ := a.keep_data hd.1 hd.2
  have hp := a.lost_zero hd.1 hd.2
  have hprice := a.cut_price hd.1 hd.2 h hr
  have hs := a.retained_limit hp h
  obtain ⟨D, hD, hw⟩ := a.cost
  have hf := Hole.retained_lower a.mass a.hm hd.1 hd.2 a.depth h (a.keep_support δ) hs
    a.hg a.hl a.param (div_pos hr hD)
  filter_upwards [hc, hu, h, hprice, hf, hw, hp.eventually_lt_const one_half_pos]
    with j hj hj' hdj hjp hjf hjw hjq
  have hb := hj _ _ rfl (a.lost_nn δ j) hjq.le hdj
  have hv := mul_le_mul_of_nonneg_left hjw (div_pos hr hD).le
  rw [← mul_assoc, div_mul_cancel₀ _ hD.ne'] at hv
  change 2 * γ j * restrictedCost (law ν (u j)) (Metric.ball (1 : Circle) δ) ≤
    r * budget γ w j at hb
  unfold Window.gap
  unfold r at *
  linarith only [hb, hv, hjf, hjp, hj']

end Thermal.Stability.Rate.Leading
