-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Apache License 2.0. See ../pinned/LICENSE and ../pinned/NOTICE.
-- Modified 27 December 2026 for the Lean 4.37.1 port. Adapted from
-- GeometricReduction.lean at revision 14d5320024ad869589bf68b3d46ccf25826f0949.
-- Updated a deprecated import and preserved the original definition names as exports.
import Mathlib.Data.Set.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Choose
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Sort

/-!
# A pair of touching atoms with twelve neighbours each

Statement and definition of neighbours by @nlhoahiep.
The geometric implication from the pair of spherical estimates is by @drdedge,
https://github.com/lefttosolve2/open-math-agents/pull/355617 .
The source problem is Flatley and Theil, arXiv 1407.0692, Conjecture 2.2.

Adapted by @bigdog69-lab from the Apache-2.0-licensed Left to Solve files.
This version uses named Mathlib imports and gives the conclusion explicitly
instead of referencing the type of a conjecture declaration.
-/

namespace PairCaps.Packing

/-- The nearest neighbours `N(z)` of `z` in `Z`: the points of `Z` at distance exactly `1`. -/
def nbrs (Z : Set (EuclideanSpace ℝ (Fin 3))) (z : EuclideanSpace ℝ (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {w | w ∈ Z ∧ dist w z = 1}

end PairCaps.Packing

namespace OMA.S_touching_close_packed_atoms_share_four_neighbours
export PairCaps.Packing (nbrs)
end OMA.S_touching_close_packed_atoms_share_four_neighbours

open OMA.S_touching_close_packed_atoms_share_four_neighbours

namespace PairCaps

private lemma unit_axis {a b : EuclideanSpace ℝ (Fin 3)} (h : dist a b = 1) :
    inner ℝ (a - b) (a - b) = 1 := by
  rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, h, one_pow]

/-- Mark one of the twelve neighbours as the axis and index the other eleven. -/
private lemma withinCap (Z : Set (EuclideanSpace ℝ (Fin 3))) (hZ : ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → 1 ≤ dist a b)
    (a b : EuclideanSpace ℝ (Fin 3)) (hb : b ∈ Z) (hba : dist b a = 1)
    (hcount : (nbrs Z a).ncard = 12) :
    ∃ x : Fin 11 → EuclideanSpace ℝ (Fin 3), Function.Injective x ∧ (∀ i, x i ∈ (nbrs Z a \ {b})) ∧
      (∀ i, inner ℝ (x i - a) (x i - a) = 1 ∧ 2 * inner ℝ (x i - a) (b - a) ≤ 1) ∧
      ∀ i j, i ≠ j → 2 * inner ℝ (x i - a) (x j - a) ≤ 1 := by
  have hmem : b ∈ nbrs Z a := ⟨hb, hba⟩
  have hc : (nbrs Z a \ {b}).ncard = 11 := by
    rw [Set.ncard_sdiff_singleton_of_mem hmem, hcount]
  have hf := Set.finite_of_ncard_pos (show 0 < (nbrs Z a \ {b}).ncard by omega)
  let := hf.fintype
  have h : Fintype.card (Fin 11) ≤ Fintype.card ↥(nbrs Z a \ {b}) := by
    rw [Fintype.card_fin, Set.fintypeCard_eq_ncard]
    exact hc.ge
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  let x : Fin 11 → EuclideanSpace ℝ (Fin 3) := fun i => (e i).val
  have hx : Function.Injective x := Subtype.val_injective.comp e.injective
  have hs (i : Fin 11) : x i ∈ (nbrs Z a \ {b}) := (e i).property
  have hpair (i : Fin 11) (y : EuclideanSpace ℝ (Fin 3)) (hy : y ∈ Z) (hya : dist y a = 1) (hne : x i ≠ y) :
      2 * inner ℝ (x i - a) (y - a) ≤ 1 := by
    have hsep := hZ (x i) (hs i).1.1 y hy hne
    have he := norm_sub_sq_real (x i - a) (y - a)
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm,
      (hs i).1.2, hya] at he
    linarith only [he, pow_le_pow_left₀ zero_le_one hsep 2]
  refine ⟨x, hx, hs, ?_, ?_⟩
  · intro i
    exact ⟨unit_axis (hs i).1.2, hpair i b hb hba (hs i).2⟩
  · intro i j hij
    exact hpair i (x j) (hs j).1.1 (hs j).1.2 (hx.ne hij)

/-- In a packing, a point outside the unit shell cannot lie inside a
unit ball around a member of the shell. -/
private lemma outside (Z : Set (EuclideanSpace ℝ (Fin 3))) (hZ : ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → 1 ≤ dist a b)
    (a y x : EuclideanSpace ℝ (Fin 3)) (hy : y ∈ Z) (hd : 1 < dist y a) (hx : x ∈ Z) (hx' : dist x a = 1) :
    2 * inner ℝ (y - a) (x - a) ≤ inner ℝ (y - a) (y - a) := by
  have hs := hZ y hy x hx (by rintro rfl; linarith)
  have he := norm_sub_sq_real (y - a) (x - a)
  rw [sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm x a, hx'] at he
  rw [real_inner_self_eq_norm_sq]
  linarith only [he, pow_le_pow_left₀ zero_le_one hs 2]

end PairCaps

namespace PairCaps.Spherical

/-- Each member of a twelve-point spherical code has four others
within squared chordal distance 7/4. -/
def H1 : Prop := ∀ (e : EuclideanSpace ℝ (Fin 3)) (u : Fin 11 → EuclideanSpace ℝ (Fin 3)),
  inner ℝ e e = 1 → (∀ i, inner ℝ (u i) (u i) = 1 ∧ 2 * inner ℝ (u i) e ≤ 1) →
  (∀ i j, i ≠ j → 2 * inner ℝ (u i) (u j) ≤ 1) →
  ∃ I : Fin 4 → Fin 11, Function.Injective I ∧
    ∀ j, 1 ≤ 8 * inner ℝ (u (I j)) e

/-- The open unit balls about the same code cover the annulus between
squared radii 1 (excluded) and 7/4 (included). -/
def H2 : Prop := ∀ (e : EuclideanSpace ℝ (Fin 3)) (u : Fin 11 → EuclideanSpace ℝ (Fin 3)),
  inner ℝ e e = 1 → (∀ i, inner ℝ (u i) (u i) = 1 ∧ 2 * inner ℝ (u i) e ≤ 1) →
  (∀ i j, i ≠ j → 2 * inner ℝ (u i) (u j) ≤ 1) →
  ∀ y : EuclideanSpace ℝ (Fin 3), 1 < inner ℝ y y → 4 * inner ℝ y y ≤ 7 →
    inner ℝ y y < 2 * inner ℝ y e ∨ ∃ i, inner ℝ y y < 2 * inner ℝ y (u i)

end PairCaps.Spherical

namespace OMA.R_touching_close_packed_atoms_share_four_neighbours_R2
open PairCaps
export PairCaps.Spherical (H1 H2)

theorem main : H1 → H2 → 
   ∀ Z : Set (EuclideanSpace ℝ (Fin 3)), (∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → 1 ≤ dist a b) →
      ∀ z ∈ Z, ∀ z' ∈ Z, dist z z' = 1 →
        (nbrs Z z).ncard = 12 → (nbrs Z z').ncard = 12 →
          4 ≤ (nbrs Z z ∩ nbrs Z z').ncard := by
  intro h1 h2 Z hZ a ha b hb hab hA hB
  have hba := (dist_comm b a).trans hab
  obtain ⟨x, hx, mx, hu⟩ := withinCap Z hZ a b hb hba hA
  obtain ⟨y, _, my, hv⟩ := withinCap Z hZ b a ha hab hB
  obtain ⟨I, hI, hclose⟩ := h1 _ _ (unit_axis hba) hu.1 hu.2
  have common (j : Fin 4) : dist (x (I j)) b = 1 := by
    have hm := mx (I j)
    have hc := hclose j
    change 1 ≤ 8 * inner ℝ (x (I j) - a) (b - a) at hc
    have hs := hZ _ hm.1.1 _ hb hm.2
    by_contra hh
    have hd := lt_of_le_of_ne hs (Ne.symm hh)
    have ht := norm_sub_sq_real (x (I j) - a) (b - a)
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm,
      hm.1.2, hba] at ht
    have hcov := h2 _ _ (unit_axis hab) hv.1 hv.2 (x (I j) - b)
      (by rw [real_inner_self_eq_norm_sq, ← dist_eq_norm]; nlinarith only [hd])
      (by rw [real_inner_self_eq_norm_sq, ← dist_eq_norm]; linarith only [hc, ht])
    have sep (u : EuclideanSpace ℝ (Fin 3)) := outside Z hZ b _ u hm.1.1 hd
    rcases hcov with h | ⟨k, h⟩
    · exact (sep a ha hab).not_gt h
    · exact (sep _ (my k).1.1 (my k).1.2).not_gt h
  have finite : (nbrs Z a ∩ nbrs Z b).Finite :=
    (Set.finite_of_ncard_pos (show 0 < (nbrs Z a).ncard by omega)).subset Set.inter_subset_left
  have sub : Set.range (x ∘ I) ⊆ nbrs Z a ∩ nbrs Z b := by
    rintro _ ⟨j, rfl⟩
    exact ⟨(mx (I j)).1, (mx (I j)).1.1, common j⟩
  have hc := Set.ncard_le_ncard sub finite
  rw [Set.ncard_range_of_injective (hx.comp hI), Nat.card_eq_fintype_card, Fintype.card_fin] at hc
  exact hc

end OMA.R_touching_close_packed_atoms_share_four_neighbours_R2
