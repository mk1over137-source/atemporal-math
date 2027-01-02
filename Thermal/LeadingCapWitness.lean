/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingCapMarked

@[expose] public section

/-!
# Two displaced labels in every sector of count at least three
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Cap


variable {n m : ℕ} {ν : Measure Circle} [ν.IsHaarMeasure] {I : Set Circle} {a : ℂ}
  {h L R : ℝ}

/-- The sectors left after computing the zero- and two-label masses. -/
def crowded (n : ℕ) (I : Set Circle) : Set (Fin n → Circle) :=
  {x | 3 ≤ (occupants I x).card}

theorem bad_split (n : ℕ) (I : Set Circle) :
    badCount n I = countSet n 0 I ∪ countSet n 2 I ∪ crowded n I := by
  rw [← count_bad_eq]
  ext x
  change (occupants I x).card ≠ 1 ↔
    ((occupants I x).card = 0 ∨ (occupants I x).card = 2) ∨ 3 ≤ (occupants I x).card
  omega

theorem crowded_measurable (n : ℕ) (hI : MeasurableSet I) :
    MeasurableSet (crowded n I) := by
  have he : crowded n I = badCount n I \ (countSet n 0 I ∪ countSet n 2 I) := by
    rw [← count_bad_eq]
    ext x
    change 3 ≤ (occupants I x).card ↔ (occupants I x).card ≠ 1 ∧
      ¬ ((occupants I x).card = 0 ∨ (occupants I x).card = 2)
    omega
  rw [he]
  exact (measurable_badCount n hI).diff
    ((measurable_countSet n 0 hI).union (measurable_countSet n 2 hI))

private theorem witnesses (i : Fin n) (x : Fin n → Circle) (hx : x ∈ crowded n I) :
    ∃ s : Finset (Fin n), s.card = 2 ∧ ∀ j ∈ s, x j ∈ (if j = i then ∅ else I) := by
  change 3 ≤ (occupants I x).card at hx
  have h : 2 ≤ ((occupants I x).erase i).card := by
    by_cases hi : i ∈ occupants I x
    · rw [Finset.card_erase_of_mem hi]
      omega
    rw [Finset.erase_eq_of_notMem hi]
    omega
  obtain ⟨s, hs, ht⟩ := Finset.exists_subset_card_eq h
  refine ⟨s, ht, ?_⟩
  intro j hj
  obtain ⟨hne, hu⟩ := Finset.mem_erase.mp (hs hj)
  rw [ite_eq_right hne]
  exact (mem_occupants I x j).mp hu

theorem crowded_assigned (hν : ν.real univ = 2 * π) (m : ℕ) (ha : ‖a‖ < 1)
    (hh : 0 ≤ h) (hg : h ≤ 1) (hI : MeasurableSet I) (hL : 0 < L) (hR : 0 < R)
    (ht : (∫ z in I, tilted h (pool m a (-a)) (-a) z ∂ν) ≤ L * R) (i : Fin (m + 1)) :
    (∫ z in crowded (m + 1) I, assigned h (pool m a (-a)) i a (-a) z
        ∂configBase ν (m + 1)) ≤ R ^ 2 * (1 + ((m : ℝ) + 1) + L) ^ (m + 1) := by
  have hc := pool_continuous m ha (opposite ha)
  have hn z := (pool_pos m ha (opposite ha) z).le
  have hi := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := ν)
  refine several_marks (f := fun j => tilted h (pool m a (-a)) (labelled i a (-a) j))
    (crowded_measurable _ hI) (witnesses i) ?_
    (fun j => tilted_nonneg _ hn (labelled_inside ha (opposite ha) i j))
    (fun j => tilted_integrable hh hg hc.measurable hn hi (labelled_inside ha (opposite ha) i j))
    hR ?_ ?_
  · intro j
    split
    · exact MeasurableSet.empty
    exact hI
  · intro j
    rw [← pool_mass hν m ha (opposite ha)]
    exact tilted_mass_le hν hh hg hc.measurable hn hi (labelled_inside ha (opposite ha) i j)
  intro j
  by_cases he : j = i
  · rw [ite_eq_left he, setIntegral_empty]
    exact (mul_pos hL hR).le
  rw [ite_eq_right he, labelled, ite_eq_right he]
  exact ht

end Thermal.Stability.Rate.Leading.Cap
