/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCompactMap

@[expose] public section

/-!
# From axial concentration to a first split
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem splitAt_of_axis {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {γ ε : ℝ}
    (hν : ν.real Set.univ = 2 * π) (hm : 0 < m) (hγ : 0 < γ) (hg : γ < 1)
    (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (P : (Fin (m + 1) → Circle) → ℝ) (ρ : Circle → ℝ),
      CircleData ν P ρ → deficit ν γ P ρ ≤ threshold (m + 1) γ →
      axisReady ν P ρ δ → splitAt ν γ ε P ρ := by
  have hc : 0 < 1 + 8 * (m + 1 : ℝ) := by positivity
  obtain ⟨η, hη, hk⟩ := diskSplit_of_reliable hν hm hγ hg (div_pos he hc)
  obtain ⟨δ, hδ, h⟩ := reliable_of_axis (ν := ν) (Nat.succ_pos m) hη
  refine ⟨δ, hδ, ?_⟩
  intro P ρ d hf ha
  obtain ⟨a, b, hs⟩ := hk P ρ d hf (h P ρ d ha)
  exact hs.normalize hν hm γ d (mul_div_cancel₀ ε hc.ne').le
end Thermal.Stability.Rate
