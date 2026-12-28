module

public import FccGlue
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! Affine gradients on a four-point simplex and their dependence on vertex data. -/

@[expose] public section

open Finset
open scoped Classical

noncomputable section

namespace Fcc

/-- A full simplex in three dimensions. -/
def fullSimplex (S : Finset Point) : Prop :=
  S.card = 4 ∧ AffineIndependent ℝ (fun x : S => x.val)

/-- Vertex coordinates on a full simplex. -/
def vertexBasis {S : Finset Point} (h : fullSimplex S) : AffineBasis S ℝ Point :=
  ⟨fun i => i.val, h.2, h.2.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by
    rw [Fintype.card_coe, h.1, finrank_euclideanSpace_fin])⟩

/-- The affine interpolant in vertex coordinates. -/
def simplexMap {S : Finset Point} (h : fullSimplex S) (w : Point → Point) (x : Point) : Point :=
  ∑ i : S, (vertexBasis h).coord i x • w i.val

/-- Gradient as a linear function of the entire field, depending only on its vertex values. -/
def simplexSlope {S : Finset Point} (h : fullSimplex S) :
    (Point → Point) →ₗ[ℝ] Point →ₗ[ℝ] Point where
  toFun w := ∑ i : S, ((vertexBasis h).coord i).linear.smulRight (w i.val)
  map_add' u v := by
    ext1 x
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, Pi.add_apply, smul_add,
      sum_add_distrib, LinearMap.add_apply]
  map_smul' a u := by
    ext1 x
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, Pi.smul_apply,
      RingHom.id_apply, LinearMap.smul_apply, smul_sum]
    exact sum_congr rfl fun i _ => smul_comm _ _ _

/-- The interpolated value at each vertex is its given value. -/
theorem simplexVertex {S : Finset Point} (h : fullSimplex S) (w : Point → Point)
    (x : Point) (hx : x ∈ S) : simplexMap h w x = w x := by
  let j : S := ⟨x, hx⟩
  change ∑ i : S, (vertexBasis h).coord i (vertexBasis h j) • w i.val = w j.val
  simp [(vertexBasis h).coord_apply, ite_smul]

/-- Chord differences are computed by the same slope, even on a boundary face. -/
theorem simplexDiff {S : Finset Point} (h : fullSimplex S) (w : Point → Point)
    (x y : Point) : simplexMap h w x - simplexMap h w y = simplexSlope h w (x - y) := by
  simp only [simplexMap, simplexSlope, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.sum_apply, LinearMap.smulRight_apply, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sub_smul]
  exact congrArg (fun t : ℝ => t • w i.val)
    (((vertexBasis h).coord i).linear_apply_vsub x y).symm

/-- Extension reproduces every affine field prescribed on the vertices. -/
theorem simplexAffine {S : Finset Point} (h : fullSimplex S) (w : Point → Point)
    (b : Point) (A : Point →ₗ[ℝ] Point) (ha : ∀ x ∈ S, w x = b + A x) (z : Point) :
    simplexMap h w z = b + A z := by
  have he (i : S) : w i.val = b + A (vertexBasis h i) := ha _ i.property
  simp only [simplexMap, he, smul_add, sum_add_distrib, ← sum_smul,
    (vertexBasis h).sum_coord_apply_eq_one, one_smul, ← map_smul, ← map_sum,
    (vertexBasis h).linear_combination_coord_eq_self]

/-- Thus the inhomogeneous part drops out of the gradient. -/
theorem simplexGradient {S : Finset Point} (h : fullSimplex S) (w : Point → Point)
    (b : Point) (A : Point →ₗ[ℝ] Point) (ha : ∀ x ∈ S, w x = b + A x) :
    simplexSlope h w = A := by
  ext1 x
  have hd := simplexDiff h w x 0
  rw [simplexAffine h w b A ha x, simplexAffine h w b A ha 0, map_zero, add_zero,
    add_sub_cancel_left, sub_zero] at hd
  exact hd.symm

/-- Agreement on the vertices of any finite face propagates to its whole convex hull. -/
theorem affineOnHull (S : Finset Point) (b : Point) (A : Point →ₗ[ℝ] Point)
    (f : Point → Point) (he : ∀ x ∈ S, f x = b + A x)
    (a : Point → ℝ) (ha : ∑ x ∈ S, a x = 1) :
    ∑ x ∈ S, a x • f x = b + A (∑ x ∈ S, a x • x) := by
  calc
    _ = ∑ x ∈ S, a x • (b + A x) := sum_congr rfl fun i hi => by rw [he i hi]
    _ = _ := by simp only [smul_add, sum_add_distrib, ← sum_smul, ha, one_smul, map_sum, map_smul]

end Fcc
