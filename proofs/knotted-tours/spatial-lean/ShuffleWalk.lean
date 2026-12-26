/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import ShuffleCSTable

/-! # Telescoping a whole vector difference into its single-bit differences -/
open Finset Function Trigap
open scoped BigOperators
namespace ShuffleCS
noncomputable section

variable {A V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A linear evaluation difference, acting on functions with values in a module. -/
def delta (p : A × A) : (A → V) →ₗ[ℝ] V where
  toFun f := f p.1 - f p.2
  map_add' f g := by simp; abel
  map_smul' r f := by simp [smul_sub]

/-- A single oriented edge of the Boolean cube. -/
def edge [DecidableEq A] (i : A) (z : A → Bool) : (A → Bool) × (A → Bool) :=
  (update z i true, update z i false)

private theorem change_one [DecidableEq A] (i : A) (z : A → Bool)
    (a b : Bool) (f : (A → Bool) → V) :
    f (update z i a) - f (update z i b) = Trigap.diff (a,b) • delta (edge i z) f := by
  cases a <;> cases b <;> simp [Trigap.diff,delta,edge]

private theorem walk [DecidableEq A] (p : (A → Bool) × (A → Bool)) (S : Finset A) :
    ∃ z : A → A → Bool, ∀ f : (A → Bool) → V,
      f (fun i => if i ∈ S then p.1 i else p.2 i) - f p.2 =
        ∑ i ∈ S, change p i • delta (edge i (z i)) f := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => p.2, fun f => by simp⟩
  | @insert i S hi ih =>
    obtain ⟨z,hz⟩ := ih
    let y := fun j => if j ∈ S then p.1 j else p.2 j
    refine ⟨update z i y,fun f => ?_⟩
    have he : (fun j => if j ∈ insert i S then p.1 j else p.2 j) = update y i (p.1 i) := by
      ext j
      by_cases hj : j = i <;> simp [hj,y]
    have hy : update y i (p.2 i) = y := by
      ext j
      by_cases hj : j = i <;> simp [hj,y,hi]
    rw [he, sum_insert hi, update_self]
    have eq := change_one i y (p.1 i) (p.2 i) f
    rw [hy] at eq
    rw [change, ← eq, ← sub_add_sub_cancel (f (update y i (p.1 i))) (f y) (f p.2)]
    refine congrArg ((f (update y i (p.1 i)) - f y) + ·) ?_
    refine (hz f).trans (sum_congr rfl fun j hj => ?_)
    rw [update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]

theorem split_vector [DecidableEq A] [Fintype A] (p : (A → Bool) × (A → Bool)) :
    ∃ z : A → A → Bool, ∀ f : (A → Bool) → V, delta p f =
      ∑ i, change p i • delta (edge i (z i)) f := by
  simpa [delta] using walk (V := V) p univ

end
end ShuffleCS
