/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import PlaneNull
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Oriented volumes of four spatial vertices -/

open PlaneNull

namespace TourObservable

/-- Determinant of the three row vectors, in the coordinate order
used by the projection frames. -/
noncomputable def det3 (a b c : Point) : ℝ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) +
    a 2 * (b 0 * c 1 - b 1 * c 0)

private theorem det3_of_independent (v : Fin 3 → Point) (h : LinearIndependent ℝ v) :
    det3 (v 0) (v 1) (v 2) ≠ 0 := by
  let e := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun i => (v i).ofLp)
  have hr : LinearIndependent ℝ M.row :=
    h.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  have hdet : M.det ≠ 0 :=
    ((M.isUnit_iff_isUnit_det).mp (Matrix.linearIndependent_row_iff_isUnit.mp hr)).ne_zero
  have he : det3 (v 0) (v 1) (v 2) = M.det := by
    rw [Matrix.det_fin_three]
    simp only [det3,M,Matrix.of_apply]
    ring
  exact he ▸ hdet

/-- A tetrahedron on four distinct labels has nonzero oriented volume. -/
theorem det3_ne {n : ℕ} {x : Fin n → Point} (hg : GeneralPosition x)
    {i j k l : Fin n} (h : [i,j,k,l].Nodup) :
    det3 (x j - x i) (x k - x i) (x l - x i) ≠ 0 := by
  let p : Fin 4 → Point := x ∘ [i,j,k,l].get
  have ha : AffineIndependent ℝ p :=
    hg 4 le_rfl _ (List.nodup_iff_injective_get.mp h)
  let f : Fin 3 → {r : Fin 4 // r ≠ 0} := fun r => ⟨r.succ,r.succ_ne_zero⟩
  have hf : Function.Injective f := fun _ _ he =>
    Fin.succ_injective 3 (congrArg Subtype.val he)
  have hl := (affineIndependent_iff_linearIndependent_vsub ℝ p 0).mp ha
  exact det3_of_independent (fun r : Fin 3 => p r.succ - p 0) (hl.comp f hf)

end TourObservable
