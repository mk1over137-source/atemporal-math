module

public import FccCharts
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! P12. Proper rotations minimizing a sum of squared residuals. -/

public section

open NormedSpace

namespace Fcc

private abbrev Op := Point →L[ℝ] Point

private theorem skew_operator {A : Point →ₗ[ℝ] Point}
    (hA : ∀ z, inner ℝ z (A z) = 0) (t : ℝ) :
    t • A.toContinuousLinearMap ∈ skewAdjoint Op := by
  have hs : Star.star A.toContinuousLinearMap = -A.toContinuousLinearMap := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    ext x : 1
    refine ext_inner_right ℝ fun y => ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    change inner ℝ x (A y) = inner ℝ (-(A x)) y
    rw [inner_neg_left, real_inner_comm y]
    have h := hA (x + y)
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hA, hA] at h
    linarith
  rw [skewAdjoint.mem_iff, star_smul, star_trivial, hs, smul_neg]

/-- The exponential is a square of another orthogonal map, so it has determinant one. -/
private theorem exp_rotation {A : Point →ₗ[ℝ] Point}
    (hA : ∀ z, inner ℝ z (A z) = 0) (t : ℝ) :
    exp (t • A.toContinuousLinearMap) ∈ unitary Op ∧
      (exp (t • A.toContinuousLinearMap)).det = 1 := by
  let +nondep : NormedAlgebra ℚ Op := .restrictScalars ℚ ℝ Op
  refine ⟨exp_mem_unitary_of_mem_skewAdjoint (skew_operator hA _), ?_⟩
  let B := (t / 2) • A.toContinuousLinearMap
  have he : t • A.toContinuousLinearMap = B + B := by
    rw [show B + B = (t / 2 + t / 2) • A.toContinuousLinearMap from (add_smul _ _ _).symm]
    rw [add_halves]
  have hu : exp B ∈ unitary Op := exp_mem_unitary_of_mem_skewAdjoint (skew_operator hA _)
  let U : OrthogonalMap := Unitary.linearIsometryEquiv ⟨exp B, hu⟩
  have hd : |(exp B).det| = 1 := by
    change |LinearMap.det (exp B).toLinearMap| = _
    rw [← LinearMap.normDet_eq_abs_det]
    exact U.toLinearIsometry.normDet_eq_one
  rw [he, exp_add_of_commute (Commute.refl _)]
  refine (LinearMap.det_comp (exp B).toLinearMap (exp B).toLinearMap).trans ?_
  change (exp B).det * (exp B).det = 1
  rw [← sq, ← sq_abs, hd, one_pow]

private theorem exp_start (A : Point →ₗ[ℝ] Point) :
    exp ((0 : ℝ) • A.toContinuousLinearMap) = (1 : Op) := by
  have hz : (0 : ℝ) • A.toContinuousLinearMap = (0 : Op) := by
    ext x : 1
    simp
  rw [hz, exp_zero]

private theorem orbit_derivative (A : Point →ₗ[ℝ] Point) (u x : Point) :
    HasDerivAt (fun t : ℝ => ‖u - exp (t • A.toContinuousLinearMap) x‖ ^ 2)
      (-(2 : ℝ) * inner ℝ (u - x) (A x)) 0 := by
  have h := (hasDerivAt_exp_smul_const A.toContinuousLinearMap (0 : ℝ)).clm_apply
    (hasDerivAt_const (0 : ℝ) x)
  have h' := (h.const_sub u).norm_sq
  simp only [exp_start A, map_zero, add_zero, inner_neg_right, mul_neg] at h'
  rw [neg_mul]
  exact h'

private theorem stationary {ι : Type*} [Fintype ι] (x u : ι → Point)
    (h : ∀ R : Op, R ∈ unitary Op → R.det = 1 →
      (∑ i, ‖u i - x i‖ ^ 2) ≤ ∑ i, ‖u i - R (x i)‖ ^ 2)
    (A : Point →ₗ[ℝ] Point) (hA : ∀ z, inner ℝ z (A z) = 0) :
    ∑ i, inner ℝ (u i - x i) (A (x i)) = 0 := by
  have hmin : IsLocalMin
      (fun t : ℝ => ∑ i, ‖u i - exp (t • A.toContinuousLinearMap) (x i)‖ ^ 2) 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    simpa only [exp_start A, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] using
      h _ (exp_rotation hA t).1 (exp_rotation hA t).2
  have hz := hmin.hasDerivAt_eq_zero
    (HasDerivAt.fun_sum (fun i _ => orbit_derivative A (u i) (x i)))
  rwa [← Finset.mul_sum, mul_eq_zero, or_iff_right (by norm_num : -(2 : ℝ) ≠ 0)] at hz

/-- Least squares over the proper orthogonal group annihilates every skew variation. -/
theorem leastRotation {ι : Type*} [Fintype ι] (x u : ι → Point) :
    ∃ R : OrthogonalMap, isRotation R ∧
      (∑ i, ‖R.symm (u i) - x i‖ ^ 2) ≤ ∑ i, ‖u i - x i‖ ^ 2 ∧
      ∀ A : Point →ₗ[ℝ] Point, (∀ z, inner ℝ z (A z) = 0) →
        ∑ i, inner ℝ (R.symm (u i) - x i) (A (x i)) = 0 := by
  let S := (unitary Op : Set Op) ∩ {R : Op | R.det = 1}
  have hS : IsCompact S :=
    isCompact_unitary.inter_right (isClosed_eq ContinuousLinearMap.continuous_det continuous_const)
  have h1 : (1 : Op) ∈ S := ⟨one_mem _, LinearMap.det_id⟩
  let f := fun R : Op => ∑ i, ‖u i - R (x i)‖ ^ 2
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨M, hM, hmin⟩ := hS.exists_isMinOn ⟨1, h1⟩ hf.continuousOn
  let R : OrthogonalMap := Unitary.linearIsometryEquiv ⟨M, hM.1⟩
  have he (T : Op) :
      (∑ i, ‖R.symm (u i) - T (x i)‖ ^ 2) = f (M * T) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← R.norm_map, map_sub, R.apply_symm_apply]
    rfl
  have he1 : (∑ i, ‖R.symm (u i) - x i‖ ^ 2) = f M := by
    have h := he 1
    rw [mul_one] at h
    exact h
  refine ⟨R, hM.2, ?_, stationary x (fun i => R.symm (u i)) ?_⟩
  · have hone : f M ≤ f 1 := hmin h1
    exact he1.trans_le hone
  intro T hT ht
  rw [he T, he1]
  apply hmin
  refine ⟨mul_mem hM.1 hT, (LinearMap.det_comp M.toLinearMap T.toLinearMap).trans ?_⟩
  change M.det * T.det = 1
  rw [show M.det = 1 from hM.2, ht, mul_one]

end Fcc
