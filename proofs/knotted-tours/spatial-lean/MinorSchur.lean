/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import TriangleRank

/-! # Selecting one row and one column of a bordered minor

If every one-step extension vanishes, the whole lower-right block has
rank bounded by the old size. This works with rectangular candidate
families, so only one pair of candidates needs to be retained.
-/

namespace ExchangeMinor

open Matrix

variable {X Y : Type*} [Fintype X] [Fintype Y] {q : ℕ}

/-- A single selected border of the block matrix. -/
def border (M : Matrix (Fin q) (Fin q) (ZMod 2))
    (B : Matrix (Fin q) Y (ZMod 2)) (C : Matrix X (Fin q) (ZMod 2))
    (D : Matrix X Y (ZMod 2)) (i : X) (j : Y) : Matrix (Fin q ⊕ Fin 1) (Fin q ⊕ Fin 1) (ZMod 2) :=
  fromBlocks M (of fun k _ => B k j) (of fun _ l => C i l) (of fun _ _ => D i j)

omit [Fintype X] in
theorem extend (M : Matrix (Fin q) (Fin q) (ZMod 2))
    (B : Matrix (Fin q) Y (ZMod 2)) (C : Matrix X (Fin q) (ZMod 2))
    (D : Matrix X Y (ZMod 2)) (hm : M.det ≠ 0) (hd : q < D.rank) :
    ∃ i j, (border M B C D i j).det ≠ 0 := by
  classical
  let _ : Invertible M := invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hm)
  by_contra! bad
  have he : D = C * M⁻¹ * B := by
    ext i j
    have h := bad i j
    rw [border,det_fromBlocks₁₁,invOf_eq_nonsing_inv,det_fin_one,
      mul_eq_zero,or_iff_right hm,Matrix.sub_apply,sub_eq_zero] at h
    simpa only [Matrix.mul_apply,of_apply] using h
  rw [he] at hd
  exact (not_le.mpr hd) ((rank_mul_le_left _ _).trans
    ((rank_mul_le_left _ _).trans (by simpa using rank_le_card_width C)))

omit [Fintype X] in
/-- Subtracting a single outer product can cost at most one in rank. -/
theorem rank_corrected (A : Matrix X Y (ZMod 2)) (f : X → ZMod 2) (g : Y → ZMod 2)
    (h : q + 1 < A.rank) : q < (A - vecMulVec f g).rank := by
  have hr (M N : Matrix X Y (ZMod 2)) : (M + N).rank ≤ M.rank + N.rank := by
    rw [← finrank_range_mulVecLin,← finrank_range_mulVecLin M,← finrank_range_mulVecLin N,
      mulVecLin_add]
    exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
      (Submodule.finrank_add_le_finrank_add_finrank _ _)
  have he := hr (A - vecMulVec f g) (vecMulVec f g)
  rw [sub_add_cancel] at he
  have := rank_vecMulVec_le f g
  omega

end ExchangeMinor
