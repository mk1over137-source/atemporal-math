/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateTrialFamily

@[expose] public section

/-!
# Lower witnesses over the full range

For every large entropy threshold there is a centred finite law with
the stated positive gap. The upper order still needs its own argument.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {n : ℕ} {γ : ℝ}
  (hν : ν.real Set.univ = 2 * π)

include hν

theorem trials_proved (hn : 2 ≤ n) (hγ : 0 < γ) (hg : γ < 1) :
    trials ν n γ := by
  cases n with
  | zero => omega
  | succ m =>
    rcases le_or_gt γ (1 / 2) with h | h
    · exact trials_through_half hν (by omega) hγ h
    exact trials_above_half hν (by omega) h hg

/-- Unconditional lower estimate, including nonemptiness and an actual witness. -/
theorem lower_all (hn : 2 ≤ n) (hγ : 0 < γ) (hg : γ < 1) :
    ∃ c T : ℝ, 0 < c ∧ ∀ t : ℝ, T ≤ t →
      (gaps ν n γ t).Nonempty ∧ BddAbove (gaps ν n γ t) ∧
      (∃ g ∈ gaps ν n γ t, c * scale γ t ≤ g) ∧
      c * scale γ t ≤ sSup (gaps ν n γ t) :=
  lower_bound_of_trials hν (by omega) hγ hg (trials_proved hν hn hγ hg)

theorem sharpOrder_of_alongEvents (hn : 2 ≤ n) (hγ : 0 < γ) (hg : γ < 1)
    (h : alongEvents ν n γ) : sharpOrder ν n γ :=
  sharpOrder_of_alongEvents_trials hν (by omega) hγ hg h (trials_proved hν hn hγ hg)

omit hν in
theorem endpoint_of_cuts
    (hc : ∀ (ν : Measure Circle) [ν.IsHaarMeasure], ν.real Set.univ = 2 * π →
      ∀ (n : ℕ) (γ : ℝ), 2 ≤ n → 0 < γ → γ < 1 → cuts ν n γ) : endpoint :=
  endpoint_of_cuts_trials hc fun _ _ hv _ _ hn hγ hg => trials_proved hv hn hγ hg

omit hν in
theorem endpoint_of_alongEvents
    (he : ∀ (ν : Measure Circle) [ν.IsHaarMeasure], ν.real Set.univ = 2 * π →
      ∀ (n : ℕ) (γ : ℝ), 2 ≤ n → 0 < γ → γ < 1 → alongEvents ν n γ) : endpoint := by
  intro μ _ hμ k g hk h0 h1
  exact sharpOrder_of_alongEvents hμ hk h0 h1 (he μ hμ k g hk h0 h1)

end Thermal.Stability.Rate
