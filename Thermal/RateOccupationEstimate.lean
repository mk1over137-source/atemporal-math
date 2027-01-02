/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateOccupationTransfer
public import Thermal.RateOccupationMoment

@[expose] public section

/-!
# Exact fixed-count deficit accounting

Retain the entropy slack. It includes both label loss and dependence between blocks.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {n k l : ℕ} {ν : Measure Circle} {I : Set Circle}
  {Q : (Fin n → Circle) → ℝ} {u : Circle → ℝ}

variable {f : (Fin k → Circle) → ℝ} {g : (Fin l → Circle) → ℝ} {h : n = k + l}

/-- The reference constant for a split with n = k + l. -/
def splitCost (n k l : ℕ) (γ : ℝ) :=
  dysonCost n γ - dysonCost k γ - dysonCost l γ - log (n.choose k)

/-- The entropy slack left after charging all possible index sets. -/
def splitSlack (ν : Measure Circle) (Q : (Fin n → Circle) → ℝ)
    (f : (Fin k → Circle) → ℝ) (g : (Fin l → Circle) → ℝ) :=
  ent (configBase ν n) Q + log (n.choose k) -
    (ent (configBase ν k) f + ent (configBase ν l) g)

theorem deficit_means (ν : Measure Circle) (γ : ℝ) (Q : (Fin n → Circle) → ℝ) (u : Circle → ℝ) :
    deficit ν γ Q u = 2 * γ * pairMean ν Q + ent (configBase ν n) Q -
      (γ * pairing ν u u + (1 - γ) * ent ν u - dysonCost n γ) := rfl

theorem AlignedLaw.deficit_identity [ν.IsHaarMeasure] (a : AlignedLaw ν Q (sorted h I Q) f g)
    (γ : ℝ) (hn : 0 < n) (hI : MeasurableSet I) (d : CircleData ν Q u)
    (hs : ∀ᵐ x ∂configBase ν n, Q x ≠ 0 → x ∈ countSet n k I) :
    deficit ν γ Q u = splitCost n k l γ +
      deficit ν γ f (I.indicator u) + deficit ν γ g (Iᶜ.indicator u) + splitSlack ν Q f g +
        2 * γ * ((∫ z, rawCross z ∂sortedLaw ν h I Q) -
          pairing ν (I.indicator u) (Iᶜ.indicator u)) := by
  have du := profile_of_law hn d
  have hp := (a.pair_budget hn hI d hs).2.2.2
  rw [deficit_means, deficit_means, deficit_means, hp, indicator_energy du hI,
    indicator_entropy du hI]
  unfold splitCost splitSlack
  ring
end Thermal.Stability.Rate
