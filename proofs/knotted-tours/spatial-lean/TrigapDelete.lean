/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import Trigap

/-! # Restricting a trilinear characteristic function to subfamilies

Replacing discarded coefficients by zero keeps the law on a common
sample space and increases the expectation. -/

namespace Trigap
open Finset
open scoped BigOperators
noncomputable section

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

theorem form_cycle (t : A → B → C → ℝ) (x : Bits A) (y : Bits B) (z : Bits C) :
    form t x y z = form (fun b c a => t a b c) y z x := by
  unfold form
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun c _ => sum_congr rfl fun a _ => by ring

variable [DecidableEq A] [DecidableEq B] [DecidableEq C]

theorem expectation_cycle (t : A → B → C → ℝ) :
    expectation t = expectation (fun b c a => t a b c) := by
  unfold expectation
  rw [expect_comm]
  refine expect_congr rfl fun y _ => ?_
  rw [expect_comm]
  exact expect_congr rfl fun z _ =>
    expect_congr rfl fun x _ => congrArg phase (form_cycle t x y z)

theorem delete_last (t : A → B → C → ℝ) (s : Finset C) :
    (expectation t).re ≤ (expectation (fun a b c => if c ∈ s then t a b c else 0)).re := by
  rw [expectation_eq,expectation_eq,Complex.ofReal_re,Complex.ofReal_re]
  refine expect_le_expect fun x _ => expect_le_expect fun y _ =>
    (delete (contract t x y) s).trans (le_of_eq ?_)
  let u := fun a b c => if c ∈ s then t a b c else 0
  have hu (c : C) (hc : c ∉ s) : factor (contract u x y c) = 1 := by
    simp [u,contract,lin,hc,factor]
  change _ = ∏ c, factor (contract u x y c)
  rw [← prod_subset (subset_univ s) (fun c _ hc => hu c hc)]
  exact prod_congr rfl fun c hc => by simp [u,contract,hc]

theorem delete_first (t : A → B → C → ℝ) (s : Finset A) :
    (expectation t).re ≤ (expectation (fun a b c => if a ∈ s then t a b c else 0)).re := by
  conv_lhs => rw [expectation_cycle]
  conv_rhs => rw [expectation_cycle]
  exact delete_last (fun b c a => t a b c) s

theorem delete_middle (t : A → B → C → ℝ) (s : Finset B) :
    (expectation t).re ≤ (expectation (fun a b c => if b ∈ s then t a b c else 0)).re := by
  conv_lhs => rw [expectation_cycle]
  conv_rhs => rw [expectation_cycle]
  exact delete_first (fun b c a => t a b c) s

/-- Deleting arbitrary coordinates in the three groups. -/
theorem delete_coordinates (t : A → B → C → ℝ) (s : Finset A) (u : Finset B) (v : Finset C) :
    (expectation t).re ≤
      (expectation (fun a b c => if a ∈ s ∧ b ∈ u ∧ c ∈ v then t a b c else 0)).re := by
  apply (delete_last t v).trans
  apply (delete_middle _ u).trans
  simpa only [←ite_and] using
    delete_first (fun a b c => if b ∈ u then if c ∈ v then t a b c else 0 else 0) s

end
end Trigap
