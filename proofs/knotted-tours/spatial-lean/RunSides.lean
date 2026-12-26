/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import ObservableValue
import RunCountCore

/-! # Reversing a single marked edge in the expanded square -/

open Function Equiv PlaneNull TourObservable CassonGauss
namespace StraightTour
noncomputable section
variable {n : ℕ}

private theorem next_inj : Injective (successor (n := n)) := by
  intro i j h
  have hh := congrArg Fin.val h
  unfold successor at hh
  split_ifs at hh <;> apply Fin.ext <;> simp only at hh <;> omega

/-- The two factors of the square mark four traversal positions each. -/
abbrev Marks (n : ℕ) := Bool × Fin 4 → Fin n

/-- Swap the endpoint labels of one edge, keeping the other labels fixed. -/
def endpoints (i : Fin n) : Perm (Fin n) := swap i (successor i)

/-- Realized segment of a tour. -/
def side (x : Fin n → Point) (i : Fin n) : Segment := (x i, x (successor i))

variable (p : Marks n) (x : Fin n → Point)

theorem side_reverse (i : Fin n) :
    side (x ∘ endpoints i) i = (side x i).swap := by
  simp [side,endpoints]

theorem side_unchanged {i j : Bool × Fin 4} (hi : Isolated p i) (h : i ≠ j) :
    side (x ∘ endpoints (p i)) (p j) = side x (p j) := by
  obtain ⟨ha,hb,hc⟩ := hi j h
  have hd := next_inj.ne ha
  simp [side,endpoints,swap_apply_of_ne_of_ne ha.symm hb.symm,
    swap_apply_of_ne_of_ne hc.symm hd.symm]

/-- Four segments carried by one of the two factors. -/
def sides (b : Bool) (j : Fin 4) : Segment := side x (p (b,j))

theorem sides_same {b : Bool} {i : Fin 4} (hi : Isolated p (b,i)) :
    sides p (x ∘ endpoints (p (b,i))) b =
      update (sides p x b) i (sides p x b i).swap := by
  funext j
  by_cases h : i = j
  · subst j
    rw [update_self]
    exact side_reverse _ _
  rw [update_of_ne (Ne.symm h)]
  exact side_unchanged p x hi (by simp [h])

theorem sides_other {a b : Bool} {i : Fin 4} (hi : Isolated p (b,i)) (ha : b ≠ a) :
    sides p (x ∘ endpoints (p (b,i))) a = sides p x a := by
  funext j
  exact side_unchanged p x hi (by simp [ha])

end
end StraightTour
