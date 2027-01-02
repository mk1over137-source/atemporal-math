/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateBalanceMain

@[expose] public section

/-!
# Small deficits in the projections of the retained law
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {γ : ℝ}

theorem small_projection (hν : ν.real Set.univ = 2 * π) (hm : 0 < m)
    (hγ : 0 < γ) (hg : γ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (I : Set Circle) (P : (Fin (m + 1) → Circle) → ℝ)
      (ρ u : Circle → ℝ) (p : ℝ), MeasurableSet I → CircleData ν P ρ →
      deficit ν γ P ρ ≤ threshold (m + 1) γ →
      (∫ x in badCount (m + 1) I, P x ∂configBase ν (m + 1)) = p →
      0 ≤ p → p ≤ 1 / 2 → p < δ →
      CircleData ν (retained p (badCount (m + 1) I) P) u →
      2 * γ * restrictedCost (law ν u) I ≤ ε / 2 →
      ∃ (f : (Fin 1 → Circle) → ℝ) (g : (Fin m → Circle) → ℝ),
        CircleData ν f (I.indicator u) ∧ CircleData ν g (Iᶜ.indicator u) ∧
        deficit ν γ f (I.indicator u) + deficit ν γ g (Iᶜ.indicator u) < ε ∧
        threshold (m + 1) γ + (deficit ν γ f (I.indicator u) + deficit ν γ g (Iᶜ.indicator u)) ≤
          deficit ν γ (retained p (badCount (m + 1) I) P) u + 2 * γ * restrictedCost (law ν u) I := by
  obtain ⟨δ, hd, h⟩ := small_retention (threshold (m + 1) γ) (half_pos hε)
  refine ⟨δ, hd, ?_⟩
  intro I P ρ u p hI d hf he hp hq hδ du hc
  have hl := (retained_bounds hν (Nat.succ_pos m) hγ hg d (measurable_badCount _ hI)
    he hp (by linarith only [hq]) du).1
  have hs := h p _ hp hq hδ (hl.trans (add_le_add_left hf _))
  obtain ⟨f, g, df, dg, hi⟩ := retained_split hm hγ.le d hI he du
  refine ⟨f, g, df, dg, ?_, ?_⟩
  · linarith only [hi, hc, hs]
  · linarith only [hi]

end Thermal.Stability.Rate
