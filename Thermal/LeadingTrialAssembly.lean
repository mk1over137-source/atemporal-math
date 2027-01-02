/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTrialBelow
public import Thermal.LeadingTrialBelt

@[expose] public section

/-!
# Uniform extraction for centred threshold trials
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {a b : ℝ}

/-- Uniform trial construction from the two local asymptotics and the
single-belt replacement estimate. -/
theorem trial_of_inputs (hν : ν.real univ = 2 * π) (hm : 0 < m)
    (ha : 0 < a) (hb : b < 1)
    (cap : capLimit ν m) (beltAsymptotic : beltLimit ν m) (transfer : beltTransfer ν m) :
    realizingTrials ν (m + 1) a b := by
  intro η hη
  change ∃ X : ℝ, ∀ γ ∈ Icc a b, ∀ x : ℝ, X ≤ x → trialAt ν (m + 1) γ x η
  by_contra h
  push Not at h
  choose γ hc x hx hfail using fun k : ℕ => h k
  obtain ⟨g, hg, φ, hφ, hγ⟩ := isCompact_Icc.tendsto_subseq hc
  have hl := ha.trans_le hg.1
  have hu := hg.2.trans_lt hb

  have hx' : Tendsto (x ∘ φ) atTop atTop :=
    (tendsto_atTop_mono hx tendsto_natCast_atTop_atTop).comp hφ.tendsto_atTop
  have ht : ∀ᶠ k in atTop, trialAt ν (m + 1) ((γ ∘ φ) k) ((x ∘ φ) k) η := by
    rcases le_or_gt g (1 / 2) with hs | hs
    · exact trials_below hν hm hl hs hγ hx' hη cap
    exact trials_above hν hm hs hu hγ hx' hη beltAsymptotic transfer
  obtain ⟨k, hk⟩ := ht.exists
  exact hfail (φ k) hk

end Thermal.Stability.Rate.Leading
