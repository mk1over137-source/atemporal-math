/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTrialAssembly
public import Thermal.LeadingTransition
public import Thermal.LeadingBeltLimit
public import Thermal.LeadingBeltTransfer
public import Thermal.LeadingCountTrial

@[expose] public section

/-!
# Realizing the centred trials and ruling out a count-independent bound
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

/-- Construction at prescribed log width, before applying the entropy cutoff. -/
theorem trial_input (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (n : ℕ) (hn : 2 ≤ n) (a b : ℝ) (ha : 0 < a) (hb : b < 1) :
    realizingTrials ν n a b := by
  obtain _ | m := n
  · omega
  have hm : 0 < m := by omega
  exact trial_of_inputs hν hm ha hb (Cap.cap_limit hν hm) (Belt.belt_limit hν hm)
    (Belt.belt_transfer hν hm)

/-- No multiple independent of the count works, even at a fixed interior temperature. -/
theorem count_obstruction (ν : Measure Circle) [ν.IsHaarMeasure]
    (hν : ν.real univ = 2 * π) (γ : ℝ) (hγ : 0 < γ) (hg : γ < 1)
    (C : ℝ) (hc : 0 < C) :
    ∃ n : ℕ, 2 ≤ n ∧ ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧ C * scale γ t < sSup (gaps ν n γ t) := by
  exact count_obstruction_of_trials ν hν γ hγ hg C hc
    fun n hn => trial_input ν hν n hn γ γ hγ hg

end Thermal.Stability.Rate.Leading
