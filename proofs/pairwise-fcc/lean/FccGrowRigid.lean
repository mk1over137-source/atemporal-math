module

public import FccCharts
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-! P11. A proper motion is controlled near a unit triangular face by the three
vertex values. A signed volume measures the transverse component. -/

public section

open scoped RealInnerProductSpace

noncomputable section

namespace Fcc

/-- The signed determinant measured in the fixed Euclidean basis. -/
private def signedTriple (x y z : Point) : ℝ :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![x, y, z]

private theorem signedTriple_le (x y z : Point) :
    |signedTriple x y z| ≤ ‖x‖ * ‖y‖ * ‖z‖ := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let o := b.toBasis.orientation
  have : Fact (Module.finrank ℝ Point = 3) := ⟨finrank_euclideanSpace_fin⟩
  have h := o.abs_volumeForm_apply_le ![x, y, z]
  rw [o.volumeForm_robust' b, Fin.prod_univ_three] at h
  exact h

private theorem signedTriple_rotation {R : OrthogonalMap} (h : isRotation R) (x y z : Point) :
    signedTriple (R x) (R y) (R z) = signedTriple x y z := by
  have he : R.toLinearEquiv.toLinearMap ∘ ![x, y, z] = ![R x, R y, R z] := by
    funext i
    fin_cases i <;> rfl
  unfold signedTriple
  rw [← he, Module.Basis.det_comp, h, one_mul]

/-- The two projections and the signed volume control all three components. -/
private theorem faceComponents {x y : Point} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : ‖x - y‖ = 1) (z : Point) :
    3 / 4 * ‖z‖ ^ 2 ≤ signedTriple x y z ^ 2 + 3 / 2 * (⟪x, z⟫ ^ 2 + ⟪y, z⟫ ^ 2) := by
  have hip : ⟪x, y⟫ = 1 / 2 := by
    nlinarith [norm_sub_sq_real x y]
  have hd : (Matrix.gram ℝ ![x, y, z]).det = signedTriple x y z ^ 2 := by
    rw [Matrix.gram_eq_conjTranspose_mul (EuclideanSpace.basisFun (Fin 3) ℝ),
      Matrix.det_mul, Matrix.det_conjTranspose, star_trivial, signedTriple,
      Module.Basis.det_apply, sq]
    rfl
  rw [← hd, Matrix.det_fin_three]
  simp only [Matrix.gram_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    show ![x, y, z] (2 : Fin 3) = z from rfl, real_inner_self_eq_norm_sq, hx, hy,
    real_inner_comm x y, real_inner_comm x z, real_inner_comm y z, hip]
  nlinarith [sq_nonneg (⟪x, z⟫ + ⟪y, z⟫)]

private theorem signedTriple_delta (x y z u v w : Point)
    (he : signedTriple x y z = signedTriple u v w) :
    signedTriple x y (z - w) =
      -(signedTriple (x - u) y w + signedTriple u (y - v) w) := by
  let Δ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
  have h₀ (t : Point) : Function.update ![x, y, w] 0 t = ![t, y, w] := by
    funext i
    fin_cases i <;> rfl
  have h₁ (t : Point) : Function.update ![u, y, w] 1 t = ![u, t, w] := by
    funext i
    fin_cases i <;> rfl
  have h₂ (t : Point) : Function.update ![x, y, z] 2 t = ![x, y, t] := by
    funext i
    fin_cases i <;> rfl
  have hx := Δ.map_update_sub ![x, y, w] 0 x u
  have hy := Δ.map_update_sub ![u, y, w] 1 y v
  have hz := Δ.map_update_sub ![x, y, z] 2 z w
  simp only [h₀] at hx
  simp only [h₁] at hy
  simp only [h₂] at hz
  unfold signedTriple at he ⊢
  rw [hx, hy, hz, he]
  ring

private theorem rotationProjection (R S : OrthogonalMap) (x z : Point) :
    |⟪R x, R z - S z⟫| ≤ ‖R x - S x‖ * ‖z‖ := by
  have he : ⟪R x, R z - S z⟫ = ⟪S x - R x, S z⟫ := by
    rw [inner_sub_right, inner_sub_left, R.inner_map_map, S.inner_map_map]
  rw [he, norm_sub_rev (R x), ← S.norm_map z]
  exact abs_real_inner_le_norm _ _

/-- Subtract the two signed volumes with the common transverse test vector. -/
private theorem rotationVolume {R S : OrthogonalMap} (hr : isRotation R) (hs : isRotation S)
    (x y z : Point) :
    |signedTriple (R x) (R y) (R z - S z)| ≤
      ‖R x - S x‖ * ‖y‖ * ‖z‖ + ‖x‖ * ‖R y - S y‖ * ‖z‖ := by
  have he := (signedTriple_rotation hr x y z).trans (signedTriple_rotation hs x y z).symm
  rw [signedTriple_delta _ _ _ _ _ _ he, abs_neg]
  refine (abs_add_le _ _).trans ?_
  simpa only [R.norm_map, S.norm_map] using
    add_le_add (signedTriple_le (R x - S x) (R y) (S z))
      (signedTriple_le (S x) (R y - S y) (S z))

private theorem rotationFaceBound {R S : OrthogonalMap} (hr : isRotation R) (hs : isRotation S)
    {x y z : Point} {d : ℝ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ‖x - y‖ = 1)
    (hz : ‖z‖ ≤ 2) (hu : ‖R x - S x‖ ≤ 2 * d) (hv : ‖R y - S y‖ ≤ 2 * d) :
    ‖R z - S z‖ ≤ 13 * d := by
  have hd : 0 ≤ d := by linarith [norm_nonneg (R x - S x)]
  have hc := faceComponents ((R.norm_map x).trans hx) ((R.norm_map y).trans hy)
    (by rw [← map_sub, R.norm_map, hxy]) (R z - S z)
  have hb (t : Point) (ht : ‖R t - S t‖ ≤ 2 * d) :
      ‖R t - S t‖ * ‖z‖ ≤ 4 * d :=
    (mul_le_mul ht hz (norm_nonneg _) (by positivity)).trans (by linarith)
  have h₁ := (rotationProjection R S x z).trans (hb x hu)
  have h₂ := (rotationProjection R S y z).trans (hb y hv)
  have h₃ := rotationVolume hr hs x y z
  rw [hx, hy, mul_one, one_mul] at h₃
  have h₄ := h₃.trans (add_le_add (hb x hu) (hb y hv))
  have hsq {a b : ℝ} (h : |a| ≤ b) : a ^ 2 ≤ b ^ 2 := sq_le_sq.mpr (h.trans (le_abs_self b))
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith [hsq h₁, hsq h₂, hsq h₄]

/-- Two proper rigid motions close on a unit equilateral face are close throughout
the ball of radius two about its first vertex. The factor fourteen is sufficient. -/
theorem triangleStability :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (R S : OrthogonalMap) (p q a b c z : Point) (d : ℝ),
      isRotation R → isRotation S → dist b a = 1 → dist c a = 1 → dist b c = 1 →
      dist z a ≤ 2 →
      dist (p + R a) (q + S a) ≤ d →
      dist (p + R b) (q + S b) ≤ d →
      dist (p + R c) (q + S c) ≤ d →
      dist (p + R z) (q + S z) ≤ K * d := by
  refine ⟨14, by norm_num, ?_⟩
  intro R S p q a b c z d hr hs hb hc hbc hz ha hb' hc'
  have hu (t : Point) (ht : dist (p + R t) (q + S t) ≤ d) :
      ‖R (t - a) - S (t - a)‖ ≤ 2 * d := by
    have h := dist_sub_sub_le (p + R t) (p + R a) (q + S t) (q + S a)
    rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub] at h
    rw [map_sub, map_sub, ← dist_eq_norm, two_mul]
    exact h.trans (add_le_add ht ha)
  have h := rotationFaceBound hr hs (x := b - a) (y := c - a) (z := z - a)
    (by rwa [← dist_eq_norm]) (by rwa [← dist_eq_norm])
    (by rwa [sub_sub_sub_cancel_right, ← dist_eq_norm])
    (by rwa [← dist_eq_norm]) (hu b hb') (hu c hc')
  have he := dist_add_add_le (p + R a) (R (z - a)) (q + S a) (S (z - a))
  rw [← dist_eq_norm] at h
  refine le_trans ?_ ((add_le_add ha h).trans (by linarith : d + 13 * d ≤ 14 * d))
  simpa only [map_sub, add_assoc, add_sub_cancel] using he

end Fcc
