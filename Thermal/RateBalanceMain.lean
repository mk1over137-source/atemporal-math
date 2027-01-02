/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateBalanceScalar

@[expose] public section

/-!
# The exact retained count and its two projections
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {I : Set Circle} {γ p : ℝ}
  {P : (Fin (m + 1) → Circle) → ℝ} {ρ u : Circle → ℝ}

theorem retained_split (hm : 0 < m) (hγ : 0 ≤ γ) (d : CircleData ν P ρ)
    (hI : MeasurableSet I) (he : (∫ x in badCount (m + 1) I, P x ∂configBase ν (m + 1)) = p)
    (du : CircleData ν (retained p (badCount (m + 1) I) P) u) :
    ∃ (f : (Fin 1 → Circle) → ℝ) (g : (Fin m → Circle) → ℝ),
      CircleData ν f (I.indicator u) ∧ CircleData ν g (Iᶜ.indicator u) ∧
      threshold (m + 1) γ + deficit ν γ f (I.indicator u) + deficit ν γ g (Iᶜ.indicator u) -
        2 * γ * restrictedCost (law ν u) I ≤
        deficit ν γ (retained p (badCount (m + 1) I) P) u := by
  have hs := retained_support d (measurable_badCount _ hI) he
  have hc : ∀ᵐ x ∂configBase ν (m + 1),
      retained p (badCount (m + 1) I) P x ≠ 0 → x ∈ countSet (m + 1) 1 I := by
    rw [← count_one_good]
    exact hs
  rw [← split_one]
  exact shifted_bound (Nat.add_comm m 1) Nat.one_pos hm hI hγ du hc

end Thermal.Stability.Rate
