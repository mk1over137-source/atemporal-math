/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateBalanceBound

@[expose] public section

/-!
# The exceptional event is precisely failure of count one
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {n : ℕ} {I : Set Circle}

theorem count_one_iff {x : Fin n → Circle} :
    x ∈ countSet n 1 I ↔ ∃! i, x i ∈ I := by
  classical
  change (occupants I x).card = 1 ↔ _
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_, fun j hj => ?_⟩
    · change x i ∈ I
      rw [← mem_occupants I x i, hi]
      exact Finset.mem_singleton_self _
    · change x j ∈ I at hj
      rw [← mem_occupants I x j, hi] at hj
      exact Finset.mem_singleton.mp hj
  · rintro ⟨i, hi, h⟩
    refine ⟨i, Finset.ext fun j => ?_⟩
    rw [mem_occupants, Finset.mem_singleton]
    exact ⟨h j, fun hji => hji.symm ▸ hi⟩

theorem count_one_good (n : ℕ) (I : Set Circle) :
    (badCount n I)ᶜ = countSet n 1 I := by
  ext x
  rw [Set.mem_compl_iff, badCount_iff, not_not, count_one_iff]

theorem split_one (m : ℕ) (γ : ℝ) :
    splitCost (m + 1) 1 m γ = threshold (m + 1) γ := by
  simp [splitCost, threshold]

end Thermal.Stability.Rate
