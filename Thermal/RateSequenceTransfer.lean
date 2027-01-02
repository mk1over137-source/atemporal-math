/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSequenceBound

@[expose] public section

/-!
# Passing from one accurate comparison to the event estimates
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem event_of_firstSplit {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {γ : ℝ}
    (hν : ν.real Set.univ = 2 * π) (hm : 0 < m) (hγ : 0 < γ) (hg : γ < 1) :
    ∃ c C ε : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε ∧
      ∀ (P : (Fin (m + 1) → Circle) → ℝ) (ρ : Circle → ℝ), admissible ν P ρ →
        deficit ν γ P ρ ≤ threshold (m + 1) γ → splitAt ν γ ε P ρ → eventAt ν γ c C P ρ := by
  obtain ⟨c, L, C, δ, hc, -, -, hδ, hq, h⟩ := event_from_split hν hm hγ hg
  obtain ⟨K, hK, hk⟩ := retained_energy hν hm hγ hg (threshold (m + 1) γ)
  obtain ⟨X, hX⟩ := eventually_atTop.1 (h.and (eventually_ge_atTop 1))
  obtain ⟨ε, he, hd, hw, hs⟩ := split_accuracy m X hδ
  refine ⟨c, max C K, ε, hc, hK.trans_le (le_max_right _ _), he, ?_⟩
  rintro P ρ ⟨d, hz⟩ hf ⟨Q, w, r, dw, hF, g, hr, a⟩
  obtain ⟨x, hx, rfl⟩ := a.depth hr hw
  obtain ⟨j, h₁⟩ := hX x hx
  have h₀ := zero_le_one.trans h₁
  obtain ⟨t, p, H, -, -, hp, hε, hh, hH, heq, fit, ev⟩ := j Q w ε dw (hF.trans hf) a hd
  have hE := measurable_badCount (m + 1)
    (show MeasurableSet (Metric.ball (1 : Circle) t) from Metric.isOpen_ball.measurableSet)
  have hn := (mul_le_mul_of_nonneg_left hε (by positivity : 0 ≤ 2 * (m + 1 : ℝ))).trans hs
  have hD := hk P Q ρ _ x p H c L d hz hf g hE heq h₀ hp hn hH fit
  refine ⟨Q, w, _, x, H, p, dw, hF, hE, heq, hε.trans (hd.le.trans hq), h₁, hh,
    ev.raise (le_max_left _ _) h₀ hh, hD.trans ?_⟩
  exact add_le_add_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) _
end Thermal.Stability.Rate
