/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEventMain

@[expose] public section

/-!
# A change of count forces a change of side
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Set

/-- At least one coordinate is in A. -/
def someIn (n : ℕ) (A : Set Circle) : Set (Fin n → Circle) :=
  ⋃ i, (fun x : Fin n → Circle => x i) ⁻¹' A

theorem measurable_someIn (n : ℕ) {A : Set Circle} (hA : MeasurableSet A) :
    MeasurableSet (someIn n A) :=
  MeasurableSet.iUnion fun i => (measurable_pi_apply i) hA

theorem changed_count {n : ℕ} {S I : Set Circle} {x : Fin n → Circle}
    (h : x ∉ badCount n S) (k : x ∈ badCount n I) :
    x ∈ someIn n ((S \ I) ∪ (I \ S)) := by
  by_contra hv
  have he (i : Fin n) : x i ∈ I ↔ x i ∈ S := by
    constructor
    · intro hi
      by_contra hs
      exact hv (mem_iUnion.mpr ⟨i, Or.inr ⟨hi, hs⟩⟩)
    · intro hs
      by_contra hi
      exact hv (mem_iUnion.mpr ⟨i, Or.inl ⟨hs, hi⟩⟩)
  rw [badCount_iff] at k h
  simp_rw [he] at k
  exact h k
end Thermal.Stability.Rate
