/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import GaussSkein

/-! # Local arrow moves away from the basepoint

A move is specified by visits on strands whose interiors contain no other
visits. Adjacency is tested in the based order. The formulas allow either
orientation on each strand.
-/

namespace GaussFormula

variable {α : Type*} [LinearOrder α]

/-- The point t lies strictly outside the closed interval from a to b. -/
def Outside (a b t : α) : Prop := (a < t ∧ b < t) ∨ (t < a ∧ t < b)

/-- The strand from a to b contains no visits in d. -/
def Clear (a b : α) (d : List (Arrow α)) : Prop :=
  ∀ y ∈ d, Outside a b y.under ∧ Outside a b y.over

/-- A kink contributes neither alone nor with any external crossing. -/
theorem move_one (x : Arrow α) (d : List (Arrow α)) (h : Clear x.under x.over d) :
    value (x :: d) = value d := by
  rw [value_cons,add_eq_left]
  refine List.sum_eq_zero ?_
  intro z hz
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
  have hh := h y hy
  unfold joint term
  unfold Outside at hh
  grind

/-- Neither of two underpasses lying on an uninterrupted strand can
contribute with the other. -/
theorem under_neighbors (x y : Arrow α)
    (h : Outside x.under y.under x.over) (g : Outside x.under y.under y.over) :
    joint x y = 0 := by
  unfold joint term
  unfold Outside at *
  grind

private theorem nearby (x y z : Arrow α) (s : y.sign = x.sign)
    (hu : Outside x.under y.under z.under ∧ Outside x.under y.under z.over)
    (ho : Outside x.over y.over z.under ∧ Outside x.over y.over z.over) :
    joint x z = joint y z := by
  unfold joint term
  unfold Outside at *
  grind

theorem external (x y : Arrow α) (d : List (Arrow α)) (s : y.sign = x.sign)
    (hu : Clear x.under y.under d) (ho : Clear x.over y.over d) :
    (d.map (joint x)).sum = (d.map (joint y)).sum := by
  exact congrArg List.sum (List.map_congr_left fun z hz => nearby x y z s (hu z hz) (ho z hz))

private theorem opposite (x y z : Arrow α) (s : y.sign = -x.sign)
    (hu : Outside x.under y.under z.under ∧ Outside x.under y.under z.over)
    (ho : Outside x.over y.over z.under ∧ Outside x.over y.over z.over) :
    joint x z + joint y z = 0 := by
  have he := nearby x {y with sign := x.sign} z rfl hu ho
  rw [he]
  simp only [joint,term,s]
  grind

/-- Remove two crossings with opposite signs and neighboring overpasses
and underpasses. Both relative orientations of the strands are allowed. -/
theorem move_two (x y : Arrow α) (d : List (Arrow α)) (s : y.sign = -x.sign)
    (h : Outside x.under y.under x.over) (g : Outside x.under y.under y.over)
    (hu : Clear x.under y.under d) (ho : Clear x.over y.over d) :
    value (x :: y :: d) = value d := by
  have hz : (d.map fun z => joint x z + joint y z).sum = 0 := by
    refine List.sum_eq_zero ?_
    intro t ht
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
    exact opposite _ _ _ s (hu z hz) (ho z hz)
  rw [List.sum_map_add] at hz
  rw [value_cons,value_cons,List.map_cons,List.sum_cons,under_neighbors _ _ h g]
  omega

end GaussFormula
