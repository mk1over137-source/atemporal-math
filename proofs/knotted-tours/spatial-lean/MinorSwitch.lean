/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import MinorDet
import EightTrialsSigned

/-! # Integer exchange expansion for four distinct vertices

Rotate the first three labels and leave the reserve at the end. The sum
of the three exchange cycles is four times the oriented triangle.
-/

namespace ExchangeMinor

open Finset TriangleRank LinkParity EightTrials Matrix

variable {α G : Type*} [AddCommGroup G]

/-- The three rotations of a triangle, keeping slot 3 for its reserve. -/
def turn : Fin 3 → Fin 4 → Fin 4 :=
  ![![0,1,2,3],![1,2,0,3],![2,0,1,3]]

theorem injective_turn (i : Fin 3) : Function.Injective (turn i) := by
  have h : ∀ j a b, turn j a = turn j b → a = b := by decide +kernel
  exact fun _ _ e => h i _ _ e

/-- The oriented face on slots 0, 1 and 2. -/
def faceSum (B : α → α → G) (x : Fin 4 → α) : G :=
  B (x 1) (x 2) - B (x 0) (x 2) + B (x 0) (x 1)

theorem switch_sum (B : α → α → G) (h : ∀ a b, B a b = -B b a) (x : Fin 4 → α) :
    (∑ i, cycle B (x ∘ turn i)) = (4 : ℕ) • faceSum B x := by
  rw [Fin.sum_univ_three]
  simp [cycle,faceSum,turn]
  rw [h (x 2) (x 1),h (x 2) (x 0),h (x 1) (x 0)]
  abel

/-- Signed linking count for two oriented triangles. -/
def faceLink (B : Cross α) (x y : Fin 4 → α) : ℤ := faceSum (faceSum B x) y

/-- Signed linking count for two exchange cycles. -/
def swapLink (B : Cross α) (x y : Fin 4 → α) : ℤ := cycle (cycle B x) y

variable [DecidableEq α] {B : Cross α} {C : Link α}

theorem swap_sum (h : Signed B C) (x y : Fin 4 → α) :
    (∑ i, ∑ j, swapLink B (x ∘ turn i) (y ∘ turn j)) = 16 * faceLink B x y := by
  have skew (a b : α) : B a b = -B b a := by
    funext c d
    exact h.left a b c d
  have right (z : Fin 4 → α) (a b : α) : cycle B z a b = -cycle B z b a := by
    simp [cycle,fun i j => h.right i j a b]
    abel
  simp only [swapLink,switch_sum _ (right _)]
  have eq : (∑ i, faceSum (cycle B (x ∘ turn i)) y) =
      faceSum (∑ i, cycle B (x ∘ turn i)) y := by
    simp [faceSum,sum_sub_distrib,sum_add_distrib]
  rw [← Finset.smul_sum,eq,switch_sum B skew]
  simp [faceSum,faceLink]
  ring

private theorem row_mod (h : Signed B C) (a b : α) (y : Fin 4 → α)
    (hn : [a,b,y 0,y 1,y 2].Nodup) :
    ((faceSum (B a b) y : ℤ) : ZMod 2) = row C {a,b} (y 0) (y 1) (y 2) := by
  simp at hn
  rw [faceSum,Int.cast_add,Int.cast_sub,h.reduces _ _ _ _ (by simp; grind),
    h.reduces _ _ _ _ (by simp; grind),h.reduces _ _ _ _ (by simp; grind)]
  simp only [LinkParity.row,sub_eq_add_neg,ZMod.neg_eq_self_mod_two]
  ac_rfl

theorem face_mod (h : Signed B C) (x y : Fin 4 → α)
    (hn : [x 0,x 1,x 2,y 0,y 1,y 2].Nodup) :
    (faceLink B x y : ZMod 2) = link C {x 0,x 1,x 2} {y 0,y 1,y 2} := by
  have eq : faceLink B x y = faceSum (B (x 1) (x 2)) y - faceSum (B (x 0) (x 2)) y +
      faceSum (B (x 0) (x 1)) y := by
    simp only [faceLink,faceSum,Pi.add_apply,Pi.sub_apply]
    abel
  simp at hn
  rw [eq,Int.cast_add,Int.cast_sub,row_mod h _ _ _ (by simp; grind),
    row_mod h _ _ _ (by simp; grind),row_mod h _ _ _ (by simp; grind),
    LinkParity.expand _ (by simp; grind) (by simp; grind)]
  simp only [sub_eq_add_neg,ZMod.neg_eq_self_mod_two]
  ac_rfl

/-- All cyclic choices for each packet slot. -/
def rotated (x : Fin 4 → Fin 4 → α) (k : Fin 4) (i : Fin 3) := x k ∘ turn i

/-- The entry with the original factor two included. -/
def coefficient (B : Cross α) (x y : Fin 4 → Fin 4 → α) (s : Options) (t : Fin 3) : ℤ :=
  2 * entry (swapLink B) (selected (rotated x) s 0) (selected (rotated y) (0,0,0) t)

theorem sum_coefficient (h : Signed B C) (x y : Fin 4 → Fin 4 → α) :
    (∑ s, ∑ t, coefficient B x y s t) = 512 * entry (faceLink B) x y := by
  unfold coefficient
  rw [sum_entry]
  simp only [entry,rotated,swap_sum h]
  ring

end ExchangeMinor
