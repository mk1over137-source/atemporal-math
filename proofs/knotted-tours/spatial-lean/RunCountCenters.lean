/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import RunCountCore

/-! # At most four centers suffice for a nonisolated configuration

Choose an inclusion-maximal family of disjoint closed neighborhoods
of occurrences. Each contains at least two of the eight occurrences.
Every other neighborhood meets a chosen one, so every occurrence is
within two local steps of a center, including at the cyclic boundary. -/

namespace StraightTour
open Finset CassonGauss Function
open scoped Classical
noncomputable section
variable {n : ℕ}

/-- The eight marked visits, with repetitions allowed in the tour slots. -/
abbrev Visits := Bool × Fin 4

/-- Equal or adjacent cyclic positions. -/
def Near (x y : Fin n) : Prop := x = y ∨ successor x = y ∨ x = successor y

theorem Near.symm {x y : Fin n} (h : Near x y) : Near y x := by
  rcases h with h | h | h
  · exact .inl h.symm
  · exact .inr (.inr h.symm)
  · exact .inr (.inl h.symm)

private def close (p : Visits → Fin n) (i : Visits) : Finset Visits :=
  univ.filter fun j => Near (p i) (p j)

private theorem mem_close (p : Visits → Fin n) (i : Visits) : i ∈ close p i :=
  mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩

private theorem two_close {p : Visits → Fin n} (hp : ¬∃ i, Isolated p i) (i : Visits) :
    2 ≤ #(close p i) := by
  have h : ¬Isolated p i := fun hi => hp ⟨i,hi⟩
  unfold Isolated at h
  push Not at h
  obtain ⟨j,hij,hj⟩ := h
  refine one_lt_card.mpr ⟨i,mem_close p _,j,mem_filter.mpr ⟨mem_univ _,?_⟩,hij⟩
  unfold Near
  tauto

/-- Every visit has a common neighbor with one of at most four centers. -/
theorem centers {p : Visits → Fin n} (hp : ¬∃ i, Isolated p i) :
    ∃ s : Finset Visits, #s ≤ 4 ∧
      ∀ i, ∃ j ∈ s, ∃ k, Near (p j) (p k) ∧ Near (p k) (p i) := by
  let family := univ.filter fun s : Finset Visits => (s : Set Visits).PairwiseDisjoint (close p)
  have he : ∅ ∈ family := mem_filter.mpr ⟨mem_univ _,by simp⟩
  obtain ⟨s,hs,hmax⟩ := exists_maximal (show family.Nonempty from ⟨∅,he⟩)
  have hd := (mem_filter.mp hs).2
  refine ⟨s,?_,?_⟩
  · have h1 := sum_le_sum (s := s) (fun i _ => two_close hp i)
    rw [sum_const,smul_eq_mul,← card_biUnion hd] at h1
    have h2 : #(s.biUnion (close p)) ≤ 8 := by
      simpa [Visits] using card_le_univ (s.biUnion (close p))
    omega
  intro i
  have hmeet : ∃ j ∈ s, ¬Disjoint (close p i) (close p j) := by
    by_contra! hall
    have hin : insert i s ∈ family := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [coe_insert]
      exact hd.insert (fun j hj _ => hall j hj)
    have hi : i ∈ s := (hmax hin (subset_insert i s)) (mem_insert_self i s)
    exact disjoint_left.mp (hall i hi) (mem_close p i) (mem_close p i)
  obtain ⟨j,hj,hij⟩ := hmeet
  obtain ⟨k,hi,hk⟩ := not_disjoint_iff.mp hij
  exact ⟨j,hj,k,(mem_filter.mp hk).2,Near.symm (mem_filter.mp hi).2⟩

end
end StraightTour
