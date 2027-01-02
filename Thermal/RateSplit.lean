/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateLawBound

@[expose] public section

/-!
# Occupation different from one

For every proposed singleton the exceptional event forces at least one
coordinate to miss its assigned side. The labels count even at collisions.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Set

variable {n : ℕ} {I : Set Circle}

/-- Wrong side for coordinate j if i is the singleton. -/
def mismatch (I : Set Circle) (i j : Fin n) := if j = i then Iᶜ else I

theorem measurable_mismatch (hI : MeasurableSet I) (i j : Fin n) :
    MeasurableSet (mismatch I i j) := by
  unfold mismatch
  split
  · exact hI.compl
  · exact hI

/-- Failure of every assignment of a singleton to the set. -/
def badCount (n : ℕ) (I : Set Circle) : Set (Fin n → Circle) :=
  ⋂ i, ⋃ j, (fun x : Fin n → Circle => x j) ⁻¹' mismatch I i j

theorem measurable_badCount (n : ℕ) (hI : MeasurableSet I) :
    MeasurableSet (badCount n I) :=
  MeasurableSet.iInter fun i => MeasurableSet.iUnion fun j =>
    (measurable_pi_apply j) (measurable_mismatch hI i j)

theorem badCount_witness {x : Fin n → Circle} (hx : x ∈ badCount n I) (i : Fin n) :
    ∃ j, x j ∈ mismatch I i j :=
  mem_iUnion.mp (mem_iInter.mp hx i)

theorem badCount_iff {x : Fin n → Circle} :
    x ∈ badCount n I ↔ ¬∃! i, x i ∈ I := by
  classical
  constructor
  · rintro hx ⟨i, hi, h⟩
    obtain ⟨j, hj⟩ := badCount_witness hx i
    by_cases he : j = i
    · subst j
      exact (show x i ∉ I by simpa [mismatch] using hj) hi
    · exact he (h j (by simpa [mismatch, he] using hj))
  intro h
  refine mem_iInter.mpr fun i => mem_iUnion.mpr ?_
  by_cases hi : x i ∈ I
  · by_contra hn
    apply h
    refine ⟨i, hi, ?_⟩
    intro j hj
    by_contra he
    exact hn ⟨j, by simpa [mismatch, he] using hj⟩
  · exact ⟨i, by simpa [mismatch] using hi⟩

end Thermal.Stability.Rate
