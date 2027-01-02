/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSequenceLimit

@[expose] public section

/-!
# The sharp order from qualitative first splits
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {γ : ℝ}

theorem tolerance_for_events (hν : ν.real Set.univ = 2 * π) (hm : 0 < m)
    (hγ : 0 < γ) (hg : γ < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ((∃ T : ℝ, ∀ (P : (Fin (m + 1) → Circle) → ℝ) (ρ : Circle → ℝ),
      admissible ν P ρ → T ≤ Stability.joint ν γ P →
      deficit ν γ P ρ < threshold (m + 1) γ → splitAt ν γ ε P ρ) →
      eventCuts ν (m + 1) γ) := by
  obtain ⟨c, C, ε, hc, hC, he, h⟩ := event_of_firstSplit hν hm hγ hg
  refine ⟨ε, he, ?_⟩
  rintro ⟨T, hT⟩
  exact ⟨c, C, T, hc, hC, fun P ρ d ht hf => h P ρ d hf.le (hT P ρ d ht hf)⟩

theorem sharpOrder_of_reachesSplit (hν : ν.real Set.univ = 2 * π) (hm : 0 < m)
    (hγ : 0 < γ) (hg : γ < 1) (h : reachesSplit ν m γ) : sharpOrder ν (m + 1) γ := by
  obtain ⟨ε, he, k⟩ := tolerance_for_events hν hm hγ hg
  have hE := k (reachesSplit_iff.mp h ε he)
  exact sharpOrder_of_events_trials hν (Nat.succ_pos m) hγ hg hE
    (trials_proved hν (by omega) hγ hg)

theorem endpoint_of_reachesSplit
    (h : ∀ (μ : Measure Circle) [μ.IsHaarMeasure], μ.real Set.univ = 2 * π →
      ∀ (k : ℕ) (g : ℝ), 0 < k → 0 < g → g < 1 → reachesSplit μ k g) : endpoint := by
  intro μ _ hμ n g hn h₀ h₁
  cases n with
  | zero => omega
  | succ k =>
    have hk : 0 < k := by omega
    exact sharpOrder_of_reachesSplit hμ hk h₀ h₁ (h μ hμ k g hk h₀ h₁)
end Thermal.Stability.Rate
