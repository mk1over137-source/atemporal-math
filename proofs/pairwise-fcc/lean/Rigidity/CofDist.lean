/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Mathlib
import Rigidity.Frobenius
import Rigidity.PiolaWeak

/-!
# Pointwise algebra for Lemma 3.7: `|F - cof F| ≲ dist(F, SO(n))`

This file collects the pointwise matrix estimates used in the proof of Lemma 3.7 of the notes
(`propFJMinterior`, case `p = 2`).

## Bridge matrices ↔ linear maps

* `CofDist.matL M : E n →L[ℝ] E n`, the linear map with matrix `M` in the standard basis,
  `matL M v i = ∑ j, M i j * v j` (row `i` = component `i`; this matches `Piola.IsWeakJacobian`,
  where `G x i j = ∂_j u_i`);
* `CofDist.toMat A`, the matrix of `A` (`toMat A i j = A e_j i`), inverse of `matL`
  (`matLE` is the linear equivalence), `toMatrix_eq_toMat` relates it to `LinearMap.toMatrix`;
* `fnorm_matL_sq : fnorm (matL M) ^ 2 = ∑ i, ∑ j, M i j ^ 2`;
* `isRotation_matL_iff`, `isRotation_iff_toMat_mem`: rotations ↔ `Matrix.specialOrthogonalGroup`.

## Main results

* `exists_fnorm_sub_cof_le`: for every `M` there is `c ≥ 0` with
  `fnorm (matL F - matL (cof F)) ≤ c * distSO (matL F)` whenever `fnorm (matL F) ≤ M`
  (and `exists_fnorm_sub_cofL_le`, the same for `cofL A := matL (cof (toMat A))`);
* `fnorm_le_two_mul_distSO`: `2√n ≤ |F|` implies `|F| ≤ 2 dist(F, SO(n))`;
* continuity / a.e.-strong measurability of `x ↦ matL (G x)` and `x ↦ distSO (matL (G x))`.

Proof of the main estimate: `cofL` is `C¹` (its entries are polynomials), hence Lipschitz
(constant `K`, operator norm) on the compact convex ball `‖A‖ ≤ max M 1`, which contains `F`
(`‖F‖ ≤ fnorm F`) and every rotation. With `R` a closest rotation and `cof R = R`,
`|F - cof F| ≤ |F - R| + |cof R - cof F| ≤ (1 + √n K) |F - R|`.
The constant `c` is not explicit.

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open Matrix Finset

namespace Rigidity.CofDist

variable {n : ℕ}

/-- The standard basis of `E n`. -/
noncomputable abbrev bE : Module.Basis (Fin n) ℝ (E n) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

/-- The linear map of `ℝⁿ` with matrix `M` in the standard basis. -/
noncomputable def matL (M : Matrix (Fin n) (Fin n) ℝ) : E n →L[ℝ] E n :=
  LinearMap.toContinuousLinearMap (Matrix.toLin bE bE M)

@[simp] lemma matL_apply (M : Matrix (Fin n) (Fin n) ℝ) (v : E n) (i : Fin n) :
    matL M v i = ∑ j, M i j * v j := by
  simp [matL, Matrix.toLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- The matrix of a linear map in the standard basis, `toMat A i j = (A e_j)_i`. -/
noncomputable def toMat (A : E n →L[ℝ] E n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => A (EuclideanSpace.single j 1) i

@[simp] lemma toMat_apply (A : E n →L[ℝ] E n) (i j : Fin n) :
    toMat A i j = A (EuclideanSpace.single j 1) i := rfl

lemma toMatrix_eq_toMat (A : E n →L[ℝ] E n) :
    LinearMap.toMatrix bE bE (A : E n →ₗ[ℝ] E n) = toMat A := by
  ext i j; simp [LinearMap.toMatrix_apply]

@[simp] lemma toMat_matL (M : Matrix (Fin n) (Fin n) ℝ) : toMat (matL M) = M := by
  ext i j; simp

@[simp] lemma matL_toMat (A : E n →L[ℝ] E n) : matL (toMat A) = A := by
  ext v i
  have hv : v = ∑ j, v j • (EuclideanSpace.single j (1:ℝ)) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  simp [mul_comm]

lemma matL_add (M N : Matrix (Fin n) (Fin n) ℝ) : matL (M + N) = matL M + matL N := by
  ext v i; simp [add_mul, Finset.sum_add_distrib]

lemma matL_sub (M N : Matrix (Fin n) (Fin n) ℝ) : matL (M - N) = matL M - matL N := by
  ext v i; simp [sub_mul, Finset.sum_sub_distrib]

lemma matL_smul (c : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) : matL (c • M) = c • matL M := by
  ext v i; simp [Finset.mul_sum, mul_assoc]

/-- `matL` as a linear equivalence. -/
noncomputable def matLE : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] (E n →L[ℝ] E n) where
  toFun := matL
  invFun := toMat
  map_add' := matL_add
  map_smul' := matL_smul
  left_inv := toMat_matL
  right_inv := matL_toMat

@[simp] lemma matLE_apply (M : Matrix (Fin n) (Fin n) ℝ) : matLE M = matL M := rfl

lemma continuous_matL : Continuous (matL : Matrix (Fin n) (Fin n) ℝ → (E n →L[ℝ] E n)) :=
  LinearMap.continuous_of_finiteDimensional (matLE (n := n)).toLinearMap

lemma continuous_toMat : Continuous (toMat : (E n →L[ℝ] E n) → Matrix (Fin n) (Fin n) ℝ) :=
  LinearMap.continuous_of_finiteDimensional (matLE (n := n)).symm.toLinearMap

lemma fnorm_matL_sq (M : Matrix (Fin n) (Fin n) ℝ) : fnorm (matL M) ^ 2 = ∑ i, ∑ j, M i j ^ 2 := by
  rw [fnorm_sq_eq_sum_apply]
  simp

lemma fnorm_matL (M : Matrix (Fin n) (Fin n) ℝ) : fnorm (matL M) = √(∑ i, ∑ j, M i j ^ 2) := by
  rw [← fnorm_matL_sq, Real.sqrt_sq (fnorm_nonneg _)]

lemma isRotation_iff_toMat_mem (A : E n →L[ℝ] E n) :
    IsRotation A ↔ toMat A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  rw [isRotation_iff_toMatrix_mem_specialOrthogonalGroup, toMatrix_eq_toMat]

lemma isRotation_matL_iff (M : Matrix (Fin n) (Fin n) ℝ) :
    IsRotation (matL M) ↔ M ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  rw [isRotation_iff_toMat_mem, toMat_matL]

lemma cof_toMat_of_isRotation {R : E n →L[ℝ] E n} (hR : IsRotation R) :
    Piola.cof (toMat R) = toMat R := by
  rw [isRotation_iff_toMat_mem, Matrix.mem_specialOrthogonalGroup_iff,
    Matrix.mem_orthogonalGroup_iff'] at hR
  exact Piola.cof_eq_self_of_rotation _ hR.1 hR.2

/-- The cofactor as a map on linear maps. -/
noncomputable def cofL (A : E n →L[ℝ] E n) : E n →L[ℝ] E n := matL (Piola.cof (toMat A))

lemma cofL_of_isRotation {R : E n →L[ℝ] E n} (hR : IsRotation R) : cofL R = R := by
  rw [cofL, cof_toMat_of_isRotation hR, matL_toMat]

/-- Entries of `cof (toMat A)`, as an element of the normed space `Fin n → Fin n → ℝ`. -/
lemma contDiff_cof_toMat :
    ContDiff ℝ 1 (fun A : E n →L[ℝ] E n => Matrix.of.symm (Piola.cof (toMat A))) := by
  refine contDiff_pi.2 fun a => contDiff_pi.2 fun j => ?_
  simp_rw [Matrix.of_symm_apply, Piola.cof_apply]
  refine ContDiff.sum fun σ _ => ?_
  split_ifs
  · refine contDiff_const.mul (contDiff_prod fun i _ => ?_)
    have h1 : ContDiff ℝ 1 (fun A : E n →L[ℝ] E n => A (EuclideanSpace.single (σ i) 1)) :=
      contDiff_id.clm_apply contDiff_const
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp h1
  · exact contDiff_const

/-- `matL` as a continuous linear map on `Fin n → Fin n → ℝ` (to use the sup norm there). -/
private noncomputable def matLpi : (Fin n → Fin n → ℝ) →L[ℝ] (E n →L[ℝ] E n) :=
  LinearMap.toContinuousLinearMap (matLE (n := n)).toLinearMap

lemma contDiff_cofL : ContDiff ℝ 1 (cofL : (E n →L[ℝ] E n) → (E n →L[ℝ] E n)) :=
  (matLpi (n := n)).contDiff.comp contDiff_cof_toMat

/-- Main estimate, for linear maps. -/
theorem exists_fnorm_sub_cofL_le (M : ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ A : E n →L[ℝ] E n, fnorm A ≤ M →
      fnorm (A - cofL A) ≤ c * distSO A := by
  set s : Set (E n →L[ℝ] E n) := Metric.closedBall 0 (max M 1)
  obtain ⟨K, hK⟩ := contDiff_cofL.contDiffOn.exists_lipschitzOnWith (s := s) one_ne_zero
    (convex_closedBall _ _) (isCompact_closedBall _ _)
  refine ⟨1 + √n * K, by positivity, fun A hA => ?_⟩
  obtain ⟨R, hR, hRA⟩ := exists_rotation_fnorm_sub_eq A
  have hAs : A ∈ s := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (opNorm_le_fnorm A).trans (hA.trans (le_max_left _ _))
  have hRs : R ∈ s := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hR.opNorm_le.trans (le_max_right _ _)
  have hL : ‖cofL R - cofL A‖ ≤ K * ‖R - A‖ := by
    have := hK.dist_le_mul R hRs A hAs
    simpa [dist_eq_norm] using this
  have h1 : fnorm (cofL R - cofL A) ≤ √n * K * fnorm (A - R) := by
    calc fnorm (cofL R - cofL A) ≤ √n * ‖cofL R - cofL A‖ := fnorm_le_sqrt_mul_opNorm _
      _ ≤ √n * (K * ‖R - A‖) := by gcongr
      _ ≤ √n * (K * fnorm (A - R)) := by
          gcongr
          rw [← norm_neg, neg_sub]; exact opNorm_le_fnorm _
      _ = _ := by ring
  have h2 : A - cofL A = (A - R) + (cofL R - cofL A) := by
    rw [cofL_of_isRotation hR]; abel
  rw [h2]
  calc fnorm ((A - R) + (cofL R - cofL A)) ≤ fnorm (A - R) + fnorm (cofL R - cofL A) :=
        fnorm_add_le _ _
    _ ≤ fnorm (A - R) + √n * K * fnorm (A - R) := by gcongr
    _ = (1 + √n * K) * distSO A := by rw [hRA]; ring

/-- Main estimate (pointwise algebra of Lemma 3.7): on matrices with Frobenius norm `≤ M`,
`|F - cof F| ≤ c(n, M) dist(F, SO(n))`. -/
theorem exists_fnorm_sub_cof_le (M : ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ F : Matrix (Fin n) (Fin n) ℝ, fnorm (matL F) ≤ M →
      fnorm (matL F - matL (Piola.cof F)) ≤ c * distSO (matL F) := by
  obtain ⟨c, hc, h⟩ := exists_fnorm_sub_cofL_le (n := n) M
  refine ⟨c, hc, fun F hF => ?_⟩
  simpa [cofL] using h (matL F) hF

/-- For large `F`, the norm is controlled by the distance to `SO(n)`. -/
lemma fnorm_le_two_mul_distSO {F : E n →L[ℝ] E n} (hF : 2 * √n ≤ fnorm F) :
    fnorm F ≤ 2 * distSO F := by
  have := fnorm_le_distSO_add F
  linarith

lemma continuous_distSO_matL :
    Continuous fun M : Matrix (Fin n) (Fin n) ℝ => distSO (matL M) :=
  continuous_distSO.comp continuous_matL

lemma continuous_fnorm_matL :
    Continuous fun M : Matrix (Fin n) (Fin n) ℝ => fnorm (matL M) :=
  continuous_fnorm.comp continuous_matL

lemma aestronglyMeasurable_matL {X : Type*} [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    {G : X → Matrix (Fin n) (Fin n) ℝ}
    (hG : ∀ i j, MeasureTheory.AEStronglyMeasurable (fun x => G x i j) μ) :
    MeasureTheory.AEStronglyMeasurable (fun x => matL (G x)) μ := by
  have : MeasureTheory.AEStronglyMeasurable (fun x => Matrix.of.symm (G x)) μ := by
    rw [aestronglyMeasurable_iff_aemeasurable]
    refine aemeasurable_pi_iff.2 fun i => aemeasurable_pi_iff.2 fun j => ?_
    exact (hG i j).aemeasurable
  exact (matLpi (n := n)).continuous.comp_aestronglyMeasurable this

lemma aestronglyMeasurable_distSO_matL {X : Type*} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {G : X → Matrix (Fin n) (Fin n) ℝ}
    (hG : ∀ i j, MeasureTheory.AEStronglyMeasurable (fun x => G x i j) μ) :
    MeasureTheory.AEStronglyMeasurable (fun x => distSO (matL (G x))) μ :=
  continuous_distSO.comp_aestronglyMeasurable (aestronglyMeasurable_matL hG)

end Rigidity.CofDist
