/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEventControl

@[expose] public section

/-!
# The exceptional event in the comparison frame
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem selected_event {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {γ : ℝ}
    (hν : ν.real Set.univ = 2 * π) (hm : 0 < m) (hγ : 0 < γ) (hg : γ < 1) :
    ∃ c L C δ : ℝ, 0 < c ∧ 0 < L ∧ L ≤ C ∧ 0 < δ ∧ δ ≤ 1 / 2 ∧
    ∀ᶠ x in atTop, ∀ (P : (Fin (m + 1) → Circle) → ℝ) (ρ : Circle → ℝ),
      CircleData ν P ρ → deficit ν γ P ρ ≤ threshold (m + 1) γ →
      poolError ν m (width x) ρ + (m + 1 : ℝ) * width x < δ →
      ∃ t : ℝ, 3 / 4 ≤ t ∧ t ≤ 5 / 4 ∧
        let E := badCount (m + 1) (Metric.ball (1 : Circle) t)
        ∀ p : ℝ, (∫ y in E, P y ∂configBase ν (m + 1)) = p → 0 ≤ p → p < δ →
          ∃ H : ℝ, 0 ≤ H ∧ H ≤ 1 / 64 ∧
            retainedFit ν γ c L (width x) H p (retained p E P) ∧ eventData ν γ c C x H p P ρ E := by
  obtain ⟨c, L, δ, hc, hL, hδ, hq, fit⟩ := selected_fit hν hm hγ hg
  obtain ⟨C, -, hl, he⟩ := event_of_fit hν hm hγ.le hg.le L
  refine ⟨c, L, C, δ, hc, hL, hl, hδ, hq, ?_⟩
  filter_upwards [he, width_small 1 zero_lt_one] with x hx hx'
  intro P ρ dr hf hj
  have hd : width x ≤ 1 := by simpa using hx'.le
  obtain ⟨t, ht, ht', h⟩ := fit (width x) P ρ (exp_pos _) hd dr hf hj
  refine ⟨t, ht, ht', ?_⟩
  intro E p hw hp hp'
  obtain ⟨H, hH, hH', hf⟩ := h p hw hp hp'
  refine ⟨H, hH, hH', hf, ?_⟩
  exact hx t ht ht' P ρ dr p hw (by linarith only [hp', hq]) c H hH
    (by linarith only [hH']) (hf.main dr hp)
end Thermal.Stability.Rate
