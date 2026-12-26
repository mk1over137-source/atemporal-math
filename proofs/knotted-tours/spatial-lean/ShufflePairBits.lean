/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import ShufflePairPerm

/-! # Relabeling all middle-exchange bits
The initial assignment is determined by the unused choices together
with the three selected arrays. Moving the lists transports these bits
and their labels by the same permutation. Retaining both vectors of
order bits makes this change of variables an explicit equivalence. -/

namespace ShuffleCS
open Equiv Finset
open scoped BigOperators
noncomputable section
variable {I A D : Type*} {n : ℕ}

/-- The bits outside the selected part of the shuffle. -/
abbrev Unused (e : Fin 3 × I × A ↪ Fin n) := {x : Fin n // x ∉ Set.range e} → Bool

/-- A bit array for each list role. -/
abbrev Arrays (I A : Type*) := (I → A → Bool) × (I → A → Bool) × (I → A → Bool)

/-- Split the role index into the three ordered arrays A, B and C. -/
def arrays : (Fin 3 × I × A → Bool) ≃ Arrays I A where
  toFun f := (fun i a => f (0,i,a),fun i a => f (1,i,a),fun i a => f (2,i,a))
  invFun x := fun z => ![x.1,x.2.1,x.2.2] z.1 z.2.1 z.2.2
  left_inv f := by
    funext ⟨r,i,a⟩
    fin_cases r <;> rfl
  right_inv _ := rfl

variable (e : Fin 3 × I × A ↪ Fin n)

/-- Split off all selected bits, leaving one bit per unused slot. -/
def unpack : (Fin n → Bool) ≃ Unused e × Arrays I A := by
  classical
  exact (piEquivPiSubtypeProd (fun x => x ∈ Set.range e) (fun _ => Bool)).trans
    ((prodComm _ _).trans (prodCongr (Equiv.refl _)
      (((ofInjective e e.injective).symm.arrowCongr (Equiv.refl Bool)).trans arrays)))

theorem unpack_apply (x : Fin n → Bool) :
    unpack e x = (fun z => x z.1,fun i a => x (e (0,i,a)),
      fun i a => x (e (1,i,a)),fun i a => x (e (2,i,a))) := rfl

/-- The original uniform experiment, with middle bits indexed by
traversal slots, and a final shared array. -/
abbrev Experiment (n : ℕ) (D : Type*) :=
  Perm (Fin n) × (Fin n → Bool) × (D → Bool)

/-- Reassemble all initial choices and send each slot to its new location. -/
def experiment (ω : Perm (Fin n) × Unused e) (x : Input A A A D I) :
    Experiment n D :=
  let s := x.2.2.2.2.1
  let t := x.2.2.2.2.2
  let v := (unpack e).symm (ω.2,x.1,x.2.1,x.2.2.1)
  (arrange e s t ω.1,v ∘ (slotPerm e s t).symm,x.2.2.2.1)

/-- The selected exchanges in the reassembled experiment are exactly
the three role arrays from the input. -/
theorem experiment_bits (ω : Perm (Fin n) × Unused e) (x : Input A A A D I) :
    unpack e ((experiment e ω x).2.1 ∘ slotPerm e x.2.2.2.2.1 x.2.2.2.2.2) =
      (ω.2,x.1,x.2.1,x.2.2.1) := by
  simp [experiment,Function.comp_assoc]

/-- Retain the order choices, so that each sample is recoverable. -/
def reassemble :
    (Perm (Fin n) × Unused e) × Input A A A D I ≃
    Experiment n D × (I → Bool) × (I → Bool) where
  toFun z := (experiment e z.1 z.2,z.2.2.2.2.2)
  invFun z :=
    let p := slotPerm e z.2.1 z.2.2
    let y := unpack e (z.1.2.1 ∘ p)
    ((z.1.1 * p,y.1),y.2.1,y.2.2.1,y.2.2.2,z.1.2.2,z.2)
  left_inv z := by
    simp [experiment,arrange,Function.comp_assoc]
  right_inv z := by
    simp [experiment,arrange,Function.comp_assoc]

open scoped Classical in
/-- Adding both order vectors and then reassembling the labels and bits
preserves the average of every complex observable. -/
theorem experiment_expect [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    [Fintype D] [DecidableEq D] (F : Experiment n D → ℂ) :
    (𝔼 ω, 𝔼 x, F (experiment e ω x)) = 𝔼 y, F y := by
  rw [← expect_product',univ_product_univ]
  refine (Fintype.expect_equiv (reassemble e) _ (fun z => F z.1) (fun _ => rfl)).trans ?_
  rw [← univ_product_univ,expect_product]
  simp

end
end ShuffleCS
