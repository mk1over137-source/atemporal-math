/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCountModel

@[expose] public section

/-!
# Integrating over the label partition

The count restriction is imposed almost everywhere. Test functions
need only be integrable on the count event.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {n k l : ℕ} {I : Set Circle}

theorem sum_cell (I : Set Circle) (k : ℕ) (f : (Fin n → Circle) → ℝ) (x : Fin n → Circle) :
    (∑ s : Label n k, (cell I s.val).indicator f x) = (countSet n k I).indicator f x := by
  by_cases hx : x ∈ countSet n k I
  · obtain ⟨s, hs⟩ := Set.mem_iUnion.mp (count_union n k I ▸ hx :
      x ∈ ⋃ s : Label n k, cell I s.val)
    rw [Finset.sum_eq_single s, Set.indicator_of_mem hs, Set.indicator_of_mem hx]
    · intro t _ ht
      refine Set.indicator_of_notMem (fun h => ht (Subtype.ext ?_)) _
      exact (show occupants I x = t.val from h).symm.trans hs
    simp
  rw [Set.indicator_of_notMem hx]
  refine Finset.sum_eq_zero fun s _ => Set.indicator_of_notMem (fun h => hx ?_) _
  rw [count_union]
  exact Set.mem_iUnion.mpr ⟨s, h⟩

theorem sum_cell_integral {μ : Measure (Fin n → Circle)} (hI : MeasurableSet I)
    {f : (Fin n → Circle) → ℝ} (hi : Integrable f μ)
    (hs : ∀ᵐ x ∂μ, f x ≠ 0 → x ∈ countSet n k I) :
    (∑ s : Label n k, ∫ x, (cell I s.val).indicator f x ∂μ) = ∫ x, f x ∂μ := by
  rw [← integral_finsetSum _ (fun _ _ => hi.indicator (measurable_cell hI _))]
  refine integral_congr_ae ?_
  filter_upwards [hs] with x hx
  rw [sum_cell]
  by_cases h : f x = 0
  · simp [Set.indicator, h]
  exact Set.indicator_of_mem (hx h) _
end Thermal.Stability.Rate
