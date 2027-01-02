/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RatePosteriorBound

@[expose] public section

/-!
# The transfer between two measurable cuts
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem count_transfer {n : ℕ} {ν : Measure Circle} {P : (Fin n → Circle) → ℝ}
    {ρ u : Circle → ℝ} {p : ℝ} {S I : Set Circle} (hn : 0 < n)
    (dr : CircleData ν P ρ) (hS : MeasurableSet S) (hI : MeasurableSet I)
    (he : (∫ x in badCount n S, P x ∂configBase ν n) = p) (hp : 0 ≤ p) (hq : p < 1)
    (du : CircleData ν (retained p (badCount n S) P) u) :
    (∫ x in badCount n I, P x ∂configBase ν n) ≤
      p + ∫ z in (S \ I) ∪ (I \ S), u z ∂ν := by
  have hA := (hS.diff hI).union (hI.diff hS)
  have hs := measurable_badCount n hS
  have hi := measurable_badCount n hI
  have ht := measurable_someIn n hA
  have hP := (block_of_circle dr).integrable
  have hQ := (block_of_circle du).integrable
  have hb := integral_mono (hP.indicator hi) ((hP.indicator hs).add (hQ.indicator ht))
    (switch_le dr.hp hp hq)
  rw [integral_add' (hP.indicator hs) (hQ.indicator ht),
    integral_indicator hi, integral_indicator hs, integral_indicator ht, he] at hb
  exact hb.trans (add_le_add le_rfl (someIn_le hn du hA))
end Thermal.Stability.Rate
