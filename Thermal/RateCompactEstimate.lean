/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCompactData

@[expose] public section

/-!
# A reliable count forces one small side
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {n k l m : ℕ} {I : Set Circle}
  {γ p ε : ℝ} {P : (Fin n → Circle) → ℝ} {ρ u : Circle → ℝ}

theorem count_blocks (hν : ν.real Set.univ = 2 * π) (hn : n = k + l) (hk : 0 < k)
    (hl : 0 < l) (hγ : 0 < γ) (hg : γ < 1) (hI : MeasurableSet I) (d : CircleData ν P ρ)
    (he : (∫ x in (countSet n k I)ᶜ, P x ∂configBase ν n) = p)
    (du : CircleData ν (retained p (countSet n k I)ᶜ P) u)
    (hδ : deficit ν γ (retained p (countSet n k I)ᶜ P) u < threshold n γ + ε / 2)
    (hc : 2 * γ * restrictedCost (law ν u) I ≤ ε / 2)
    (hε : ε ≤ splitModulus γ n) :
    (k = 1 ∨ l = 1) ∧ ∃ (f : (Fin k → Circle) → ℝ) (g : (Fin l → Circle) → ℝ),
      CircleData ν f (I.indicator u) ∧ CircleData ν g (Iᶜ.indicator u) ∧
      deficit ν γ f (I.indicator u) + deficit ν γ g (Iᶜ.indicator u) < ε := by
  have hs := retained_support d (measurable_countSet n k hI).compl he
  rw [compl_compl] at hs
  obtain ⟨f, g, df, dg, hf⟩ := shifted_bound hn hk hl hI hγ.le du hs
  constructor
  · by_contra! h
    have hu : 1 < k := by omega
    have hv : 1 < l := by omega
    linarith only [hδ, hc, hf, hε, splitCost_interior hγ hg hn hu hv,
      df.nonneg hν hγ hg hk, dg.nonneg hν hγ hg hl]
  · refine ⟨f, g, df, dg, ?_⟩
    linarith only [hf, hc, hδ, splitCost_ge hγ hg hn hk hl]
end Thermal.Stability.Rate
