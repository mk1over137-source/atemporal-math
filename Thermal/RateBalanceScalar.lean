/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateBalanceTransfer

@[expose] public section

/-!
# Small exceptional mass gives a uniform deficit budget
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

/-- The entropy error is kept outside the retained deficit. -/
theorem small_retention (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p F : ℝ, 0 ≤ p → p ≤ 1 / 2 → p < δ →
      (1 - p) * F ≤ T + binEntropy p → F < T + ε := by
  have h : Continuous (fun p => binEntropy p + p * (T + ε)) :=
    binEntropy_continuous.add (continuous_id.mul continuous_const)
  obtain ⟨δ, hd, hc⟩ := Metric.continuousAt_iff.mp (h.continuousAt (x := 0)) ε hε
  refine ⟨δ, hd, ?_⟩
  intro p F hp hq hδ hf
  have hd' : dist p 0 < δ := by rwa [Real.dist_eq, sub_zero, abs_of_nonneg hp]
  have hi := hc hd'
  simp only [Real.dist_eq, binEntropy_zero, zero_mul, add_zero, sub_zero] at hi
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1 - p by linarith only [hq])
  linarith only [hf, (abs_lt.mp hi).2]

end Thermal.Stability.Rate
