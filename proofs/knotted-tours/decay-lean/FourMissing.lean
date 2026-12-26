/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import FourDecay

/-! # Vanishing mixed differences of terms omitting a slot -/

namespace ShuffleCS

variable {n : ℕ} {X : Fin n → Type*}

private theorem cube_of_zero (f : (∀ i, X i) → ℝ) (h : ∀ x, f x = 0)
    (p : ∀ i, X i × X i) : cube f p = 0 := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    rw [cube]
    apply ih
    intro y
    rw [h,h,sub_zero]

/-- A term independent of one coordinate has zero full mixed difference,
even for heterogeneous slots and arbitrary pairs of samples. -/
theorem cube_missing (f : (∀ i, X i) → ℝ) (j : Fin n)
    (h : ∀ x y, (∀ i, i ≠ j → x i = y i) → f x = f y)
    (p : ∀ i, X i × X i) : cube f p = 0 := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [cube]
    cases j using Fin.cases with
    | zero =>
      apply cube_of_zero
      intro y
      apply sub_eq_zero.mpr
      apply h
      intro i hi
      cases i using Fin.cases with
      | zero => exact (hi rfl).elim
      | succ k => simp only [Fin.cons_succ]
    | succ j =>
      apply ih _ j
      intro x y he
      have lift (a : X 0) : f (Fin.cons a x) = f (Fin.cons a y) := by
        apply h
        intro i hi
        cases i using Fin.cases with
        | zero => simp only [Fin.cons_zero]
        | succ k =>
          rw [Fin.cons_succ,Fin.cons_succ]
          exact he k (fun e => hi (congrArg Fin.succ e))
      rw [lift,lift]

end ShuffleCS

namespace FourWalk

theorem missing {g m : ℕ} (f : Input g m → ℝ) (j : Fin 4)
    (h : ∀ x y : Input g m, (∀ i, i ≠ j → x i = y i) → f x = f y) (p : Both g m) :
    ShuffleCS.cube (X := fun _ : Fin 4 => Bits g m) f p = 0 :=
  ShuffleCS.cube_missing (X := fun _ : Fin 4 => Bits g m) f j h p

end FourWalk
