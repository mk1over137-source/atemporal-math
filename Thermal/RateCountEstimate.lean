/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateThreshold

@[expose] public section

/-!
# Changing which side comes first
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem occupants_compl {n : ℕ} (I : Set Circle) (x : Fin n → Circle) :
    occupants Iᶜ x = (occupants I x)ᶜ := by
  ext i
  simp only [mem_occupants, Set.mem_compl_iff, Finset.mem_compl]

theorem countSet_compl {n k l : ℕ} (I : Set Circle) (hn : n = k + l) :
    countSet n k I = countSet n l Iᶜ := by
  ext x
  change (occupants I x).card = k ↔ (occupants Iᶜ x).card = l
  rw [occupants_compl, Finset.card_compl, Fintype.card_fin]
  have h := Finset.card_le_univ (occupants I x)
  rw [Fintype.card_fin] at h
  omega

theorem count_bad_eq (n : ℕ) (I : Set Circle) :
    (countSet n 1 I)ᶜ = badCount n I := by
  rw [← count_one_good, compl_compl]
end Thermal.Stability.Rate
