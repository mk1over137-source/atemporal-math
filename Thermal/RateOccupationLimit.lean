/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateOccupationControl

@[expose] public section

/-!
# The fixed-count inequality with both cross expectations

This comparison does not use symmetry of the original density.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {n k l : ℕ} {ν : Measure Circle} {I : Set Circle}
  {Q : (Fin n → Circle) → ℝ} {u : Circle → ℝ}

variable [ν.IsHaarMeasure]

theorem fixed_count (h : n = k + l) (hk : 0 < k) (hl : 0 < l) (hI : MeasurableSet I)
    (γ : ℝ) (d : CircleData ν Q u)
    (hs : ∀ᵐ x ∂configBase ν n, Q x ≠ 0 → x ∈ countSet n k I) :
    ∃ f g, AlignedLaw ν Q (sorted h I Q) f g ∧
      CircleData ν f (I.indicator u) ∧ CircleData ν g (Iᶜ.indicator u) ∧
      Integrable rawCross (sortedLaw ν h I Q) ∧ Integrable rawCross (independentLaw ν f g) ∧
      splitCost n k l γ + deficit ν γ f (I.indicator u) + deficit ν γ g (Iᶜ.indicator u) +
        2 * γ * ((∫ z, rawCross z ∂sortedLaw ν h I Q) -
          ∫ z, rawCross z ∂independentLaw ν f g) ≤ deficit ν γ Q u := by
  have hn : 0 < n := by omega
  obtain ⟨f, g, a⟩ := sorted_blocks h hI (block_of_circle d) hs
  obtain ⟨df, dg, hi, -⟩ := a.pair_budget hn hI d hs
  obtain ⟨hj, he⟩ := independent_mean hk hl df dg
  refine ⟨f, g, a, df, dg, hi, hj, ?_⟩
  have hb : 0 ≤ splitSlack ν Q f g := sub_nonneg.mpr a.bound
  rw [he, a.deficit_identity γ hn hI d hs]
  exact add_le_add (le_add_of_nonneg_right hb) le_rfl
end Thermal.Stability.Rate
