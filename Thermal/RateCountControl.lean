/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCountScalar

@[expose] public section

/-!
# Support of the two blocks

No sorting by angular position. Membership in a sector is enough.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {n k l : ℕ} {I : Set Circle} {ν : Measure Circle} {Q : (Fin n → Circle) → ℝ}

theorem sorted_support (h : n = k + l) (I : Set Circle) (Q : (Fin n → Circle) → ℝ)
    {z : (Fin k → Circle) × (Fin l → Circle)} (hz : sorted h I Q z ≠ 0) :
    (∀ i, z.1 i ∈ I) ∧ (∀ j, z.2 j ∈ Iᶜ) := by
  obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  let x := (align h s).symm z
  have hx : x ∈ cell I s.val := by
    by_contra hn
    exact hs (Set.indicator_of_notMem hn _)
  have he : align h s x = z := (align h s).apply_symm_apply _
  rw [← he]
  constructor
  · intro i
    rw [(align_coordinates h s x).1 i]
    exact (mem_cell.mp hx _).mpr (labelOrder_inl h s i)
  intro j
  rw [(align_coordinates h s x).2 j]
  exact fun hj => labelOrder_inr h s j ((mem_cell.mp hx _).mp hj)

theorem coords_support {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X → Fin n → Circle} (hT : Measurable T) (hI : MeasurableSet I)
    (h : ∀ᵐ x ∂μ, ∀ i, T x i ∈ I) :
    ∀ᵐ z ∂totalCoords (μ.map T), z ∈ I := by
  refine ae_finsetSum_measure_iff.mpr fun i _ => ?_
  rw [Measure.map_map (measurable_pi_apply _) hT]
  exact (ae_map_iff ((measurable_pi_apply _).comp hT).aemeasurable hI).mpr
    (h.mono fun _ hx => hx i)
end Thermal.Stability.Rate
