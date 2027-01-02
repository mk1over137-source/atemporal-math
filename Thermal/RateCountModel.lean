/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCountData

@[expose] public section

/-!
# Measurability and the precise count partition

The cells are disjoint for any set of positions, including the
empty set and the whole circle.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {n k l : ℕ} {I : Set Circle}

theorem mem_cell {s : Finset (Fin n)} {x : Fin n → Circle} :
    x ∈ cell I s ↔ ∀ i, x i ∈ I ↔ i ∈ s := by
  show occupants I x = s ↔ _
  simp only [Finset.ext_iff, mem_occupants]

theorem measurable_cell (hI : MeasurableSet I) (s : Finset (Fin n)) :
    MeasurableSet (cell I s) := by
  have he : cell I s = ⋂ i, (fun x => x i) ⁻¹' (if i ∈ s then I else Iᶜ) := by
    ext x
    rw [mem_cell, Set.mem_iInter]
    refine forall_congr' fun i => ?_
    by_cases hi : i ∈ s <;> simp [hi]
  rw [he]
  apply MeasurableSet.iInter
  intro i
  apply measurable_pi_apply i
  split
  · exact hI
  · exact hI.compl

theorem count_union (n k : ℕ) (I : Set Circle) :
    countSet n k I = ⋃ s : Label n k, cell I s.val := by
  ext x
  rw [Set.mem_iUnion]
  constructor
  · intro h
    exact ⟨⟨occupants I x, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h⟩⟩, rfl⟩
  rintro ⟨s, hs⟩
  exact (congrArg Finset.card (show occupants I x = s.val from hs)).trans (label_size s)

theorem measurable_countSet (n k : ℕ) (hI : MeasurableSet I) :
    MeasurableSet (countSet n k I) := by
  rw [count_union]
  exact MeasurableSet.iUnion fun _ => measurable_cell hI _
end Thermal.Stability.Rate
