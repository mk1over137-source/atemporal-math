/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import ShufflePairCore
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-! # Permuting the lists and preserving the uniform shuffle -/

namespace ShuffleCS
open Equiv Finset Trigap
open scoped BigOperators
noncomputable section

variable {I A : Type*} {n : ℕ}

/-- Apply the A-B exchange and then put the third list first if requested. -/
def listPerm (s t : Bool) : Perm (Fin 3) :=
  (if t then swap 1 2 * swap 0 2 else 1) * (if s then swap 0 1 else 1)

theorem listPerm_val (s t : Bool) (r : Fin 3) :
    (listPerm s t r).val = listRank s t r := by
  cases s <;> cases t <;> fin_cases r <;> decide

/-- All groups act independently on their own three lists. -/
def listsPerm (s t : I → Bool) : Perm (Fin 3 × I × A) where
  toFun x := (listPerm (s x.2.1) (t x.2.1) x.1,x.2)
  invFun x := ((listPerm (s x.2.1) (t x.2.1)).symm x.1,x.2)
  left_inv x := by simp
  right_inv x := by simp

variable (e : Fin 3 × I × A ↪ Fin n)

/-- Send old slots to their new locations, acting only on the selected blocks. -/
def slotPerm (s t : I → Bool) : Perm (Fin n) :=
  (listsPerm s t).viaEmbedding e

theorem slotPerm_apply (s t : I → Bool) (r : Fin 3) (i : I) (a : A) :
    slotPerm e s t (e (r,i,a)) = e (listPerm (s i) (t i) r,i,a) :=
  Perm.viaEmbedding_apply _ _ _

theorem slotPerm_outside (s t : I → Bool) {x : Fin n} (hx : x ∉ Set.range e) :
    slotPerm e s t x = x :=
  Perm.viaEmbedding_apply_of_notMem _ _ x hx

/-- The permutation giving the label at each new location. -/
def arrange (s t : I → Bool) (π : Perm (Fin n)) : Perm (Fin n) :=
  π * (slotPerm e s t)⁻¹

theorem arrange_slot (s t : I → Bool) (π : Perm (Fin n)) (x : Fin n) :
    arrange e s t π (slotPerm e s t x) = π x := by
  rw [arrange,Perm.mul_apply,Perm.inv_eq_iff_eq.mpr rfl]

theorem arrange_outside (s t : I → Bool) (π : Perm (Fin n)) {x : Fin n}
    (hx : x ∉ Set.range e) : arrange e s t π x = π x := by
  simpa only [slotPerm_outside e s t hx] using arrange_slot e s t π x

theorem arrange_expect (s t : I → Bool) (F : Perm (Fin n) → ℂ) :
    (𝔼 π, F (arrange e s t π)) = 𝔼 π, F π :=
  Fintype.expect_equiv (Equiv.mulRight (slotPerm e s t)⁻¹) _ _ (fun _ => rfl)


end
end ShuffleCS
