/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RatePosteriorModel

@[expose] public section

/-!
# A comparison event with no second count hypothesis
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem event_from_split {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {γ : ℝ}
    (hν : ν.real Set.univ = 2 * π) (hm : 0 < m) (hγ : 0 < γ) (hg : γ < 1) :
    ∃ c L C δ : ℝ, 0 < c ∧ 0 < L ∧ L ≤ C ∧ 0 < δ ∧ δ ≤ 1 / 2 ∧
    ∀ᶠ x in atTop, ∀ (P : (Fin (m + 1) → Circle) → ℝ) (ρ : Circle → ℝ) (B : ℝ),
      CircleData ν P ρ → deficit ν γ P ρ ≤ threshold (m + 1) γ →
      firstSplit ν P (width x) B → B < δ →
      ∃ t p H : ℝ, 3 / 4 ≤ t ∧ t ≤ 5 / 4 ∧ 0 ≤ p ∧ p ≤ B ∧ 0 ≤ H ∧ H ≤ 1 / 64 ∧
        let E := badCount (m + 1) (Metric.ball (1 : Circle) t)
        (∫ y in E, P y ∂configBase ν (m + 1)) = p ∧
        retainedFit ν γ c L (width x) H p (retained p E P) ∧ eventData ν γ c C x H p P ρ E := by
  obtain ⟨c, L, C, δ, hc, hL, hl, hδ, hq, h⟩ := selected_event hν hm hγ hg
  refine ⟨c, L, C, δ, hc, hL, hl, hδ, hq, ?_⟩
  filter_upwards [h, width_small 1 zero_lt_one] with x hx hx'
  intro P ρ B dr hf hs hb
  have hd : width x ≤ 1 := by simpa using hx'.le
  obtain ⟨hj, hu⟩ := hs.bounds hν (exp_pos _) hd dr
  obtain ⟨t, ht, ht', he⟩ := hx P ρ dr hf (hj.trans_lt hb)
  have hp := hu t ht ht'
  have hE := measurable_badCount (m + 1)
    (show MeasurableSet (Metric.ball (1 : Circle) t) from Metric.isOpen_ball.measurableSet)
  have hz := setIntegral_nonneg (μ := configBase ν (m + 1)) (f := P) hE (fun y _ => dr.hp y)
  obtain ⟨H, hH, hH', fit, ev⟩ := he _ rfl hz (hp.trans_lt hb)
  exact ⟨t, _, H, ht, ht', hz, hp, hH, hH', rfl, fit, ev⟩
end Thermal.Stability.Rate
