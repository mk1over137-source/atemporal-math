/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.Liouville

/-!
# The Frobenius norm and the distance to `SO(n)`

For `A : ℝⁿ →L[ℝ] ℝⁿ` we define the Frobenius norm
`fnorm A = √(∑ᵢ ‖A eᵢ‖²)` and the distance `distSO F = inf_{R ∈ SO(n)} fnorm (F - R)`
to the set of rotations.  We prove the basic properties (norm axioms, comparison with the
operator norm, invariance under rotations and adjoints), compactness of `SO(n)`, existence of a
closest rotation, and the pointwise linearization estimate
`|F + Fᵀ - 2 Id| ≤ 2 dist(F, SO(n)) + 4 |F - Id|²`.

The code was written by Claude Sonnet 5.5 (Anthropic), under the guidance of the author.
-/

open scoped InnerProductSpace

namespace Rigidity

variable {n : ℕ}

/-- Frobenius norm of a linear map of `ℝⁿ`. -/
noncomputable def fnorm (A : E n →L[ℝ] E n) : ℝ :=
  √(∑ i, ‖A (EuclideanSpace.single i 1)‖ ^ 2)

/-- The vector `(A e_j)_j` in `PiLp 2`. -/
private noncomputable def fvec (A : E n →L[ℝ] E n) : PiLp 2 (fun _ : Fin n => E n) :=
  WithLp.toLp 2 (fun j => A (EuclideanSpace.single j 1))

private lemma fnorm_eq_norm_fvec (A : E n →L[ℝ] E n) : fnorm A = ‖fvec A‖ := by
  rw [PiLp.norm_eq_of_L2]; rfl

private lemma fvec_add (A B : E n →L[ℝ] E n) : fvec (A + B) = fvec A + fvec B := by
  ext j : 1; simp [fvec]

private lemma fvec_sub (A B : E n →L[ℝ] E n) : fvec (A - B) = fvec A - fvec B := by
  ext j : 1; simp [fvec]

private lemma fvec_smul (c : ℝ) (A : E n →L[ℝ] E n) : fvec (c • A) = c • fvec A := by
  ext j : 1; simp [fvec]

private lemma fvec_neg (A : E n →L[ℝ] E n) : fvec (-A) = -fvec A := by
  ext j : 1; simp [fvec]

lemma fnorm_sq (A : E n →L[ℝ] E n) :
    fnorm A ^ 2 = ∑ i, ‖A (EuclideanSpace.single i 1)‖ ^ 2 := by
  unfold fnorm
  rw [Real.sq_sqrt]
  positivity

lemma fnorm_nonneg (A : E n →L[ℝ] E n) : 0 ≤ fnorm A := Real.sqrt_nonneg _

lemma fnorm_sq_eq_sum_apply (A : E n →L[ℝ] E n) :
    fnorm A ^ 2 = ∑ i, ∑ j, (A (EuclideanSpace.single j 1) i) ^ 2 := by
  rw [fnorm_sq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  simp

lemma fnorm_sq_eq_sum_inner (A : E n →L[ℝ] E n) :
    fnorm A ^ 2 =
      ∑ i, ∑ j, (⟪(EuclideanSpace.single i 1 : E n), A (EuclideanSpace.single j 1)⟫_ℝ) ^ 2 := by
  rw [fnorm_sq_eq_sum_apply]
  simp [EuclideanSpace.inner_single_left]

@[simp] lemma fnorm_zero : fnorm (0 : E n →L[ℝ] E n) = 0 := by simp [fnorm]

lemma fnorm_neg (A : E n →L[ℝ] E n) : fnorm (-A) = fnorm A := by
  rw [fnorm_eq_norm_fvec, fnorm_eq_norm_fvec, fvec_neg, norm_neg]

lemma fnorm_add_le (A B : E n →L[ℝ] E n) : fnorm (A + B) ≤ fnorm A + fnorm B := by
  rw [fnorm_eq_norm_fvec, fnorm_eq_norm_fvec, fnorm_eq_norm_fvec, fvec_add]
  exact norm_add_le _ _

lemma fnorm_sub_le (A B : E n →L[ℝ] E n) : fnorm (A - B) ≤ fnorm A + fnorm B := by
  rw [sub_eq_add_neg]
  simpa [fnorm_neg] using fnorm_add_le A (-B)

lemma fnorm_smul (c : ℝ) (A : E n →L[ℝ] E n) : fnorm (c • A) = |c| * fnorm A := by
  rw [fnorm_eq_norm_fvec, fnorm_eq_norm_fvec, fvec_smul, norm_smul, Real.norm_eq_abs]

lemma fnorm_eq_zero_iff (A : E n →L[ℝ] E n) : fnorm A = 0 ↔ A = 0 := by
  constructor
  · intro h
    rw [fnorm_eq_norm_fvec, norm_eq_zero] at h
    ext v : 1
    have hv : v = ∑ j, v j • (EuclideanSpace.single j (1:ℝ)) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have : ∀ j, A (EuclideanSpace.single j 1) = 0 := fun j => by
      have := congrArg (fun x : PiLp 2 (fun _ : Fin n => E n) => x j) h
      simpa [fvec] using this
    rw [hv, map_sum]
    simp [this]
  · rintro rfl; simp

lemma abs_fnorm_sub_fnorm_le (A B : E n →L[ℝ] E n) : |fnorm A - fnorm B| ≤ fnorm (A - B) := by
  rw [abs_le]
  constructor
  · have := fnorm_add_le A (B - A)
    rw [← fnorm_neg (A - B), neg_sub]; simp at this; linarith
  · have := fnorm_add_le (A - B) B
    simp only [sub_add_cancel] at this; linarith

lemma abs_apply_le_fnorm (A : E n →L[ℝ] E n) (i j : Fin n) :
    |A (EuclideanSpace.single j 1) i| ≤ fnorm A := by
  apply abs_le_of_sq_le_sq' _ (fnorm_nonneg _) |>.elim (fun h1 h2 => abs_le.2 ⟨h1, h2⟩)
  rw [fnorm_sq_eq_sum_apply]
  calc A (EuclideanSpace.single j 1) i ^ 2 ≤ ∑ j', (A (EuclideanSpace.single j' 1) i) ^ 2 :=
        Finset.single_le_sum (f := fun j' => (A (EuclideanSpace.single j' 1) i) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    _ ≤ _ := Finset.single_le_sum (f := fun i' => ∑ j', (A (EuclideanSpace.single j' 1) i') ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)

lemma norm_apply_le_fnorm_mul (A : E n →L[ℝ] E n) (v : E n) : ‖A v‖ ≤ fnorm A * ‖v‖ := by
  have hv : v = ∑ j, v j • (EuclideanSpace.single j (1:ℝ)) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have h1 : ‖A v‖ ≤ ∑ j, |v j| * ‖A (EuclideanSpace.single j 1)‖ := by
    conv_lhs => rw [hv, map_sum]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    rw [map_smul, norm_smul, Real.norm_eq_abs]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => |v j|)
    (fun j => ‖A (EuclideanSpace.single j 1)‖)
  have h3 : ∑ j, |v j| ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp
  rw [h3, ← fnorm_sq] at h2
  have h4 : (∑ j, |v j| * ‖A (EuclideanSpace.single j 1)‖) ^ 2 ≤ (fnorm A * ‖v‖) ^ 2 := by
    rw [mul_pow]; linarith
  have h5 : 0 ≤ fnorm A * ‖v‖ := mul_nonneg (fnorm_nonneg _) (norm_nonneg _)
  exact h1.trans (abs_le_of_sq_le_sq' h4 h5).2

lemma opNorm_le_fnorm (A : E n →L[ℝ] E n) : ‖A‖ ≤ fnorm A :=
  A.opNorm_le_bound (fnorm_nonneg _) (norm_apply_le_fnorm_mul A)

lemma fnorm_le_sqrt_mul_opNorm (A : E n →L[ℝ] E n) : fnorm A ≤ √n * ‖A‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [fnorm_sq, mul_pow, Real.sq_sqrt (by positivity)]
  calc ∑ i, ‖A (EuclideanSpace.single i 1)‖ ^ 2 ≤ ∑ _i : Fin n, ‖A‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have := A.le_opNorm (EuclideanSpace.single i (1:ℝ))
        simp only [PiLp.norm_single, norm_one, mul_one] at this
        exact pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = _ := by simp

lemma fnorm_comp_le (A B : E n →L[ℝ] E n) : fnorm (A ∘L B) ≤ fnorm A * fnorm B := by
  apply le_of_sq_le_sq _ (mul_nonneg (fnorm_nonneg _) (fnorm_nonneg _))
  rw [fnorm_sq, mul_pow, fnorm_sq B, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have := norm_apply_le_fnorm_mul A (B (EuclideanSpace.single i 1))
  simp only [ContinuousLinearMap.comp_apply]
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) this 2

lemma fnorm_comp_of_norm_eq_left (A B : E n →L[ℝ] E n) (hB : ∀ v, ‖B v‖ = ‖v‖) :
    fnorm (B ∘L A) = fnorm A := by
  unfold fnorm; simp [hB]

section Adjoint

lemma fnorm_sq_adjoint_le (A : E n →L[ℝ] E n) :
    fnorm (ContinuousLinearMap.adjoint A) ^ 2 = fnorm A ^ 2 := by
  rw [fnorm_sq_eq_sum_inner, fnorm_sq_eq_sum_inner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]

lemma fnorm_adjoint (A : E n →L[ℝ] E n) : fnorm (ContinuousLinearMap.adjoint A) = fnorm A := by
  have := fnorm_sq_adjoint_le A
  exact (sq_eq_sq₀ (fnorm_nonneg _) (fnorm_nonneg _)).1 this

/-- A norm-preserving map has norm-preserving adjoint, and is a two-sided inverse of it. -/
lemma comp_adjoint_of_norm_eq (A : E n →L[ℝ] E n) (hA : ∀ v, ‖A v‖ = ‖v‖) :
    A ∘L ContinuousLinearMap.adjoint A = 1 := by
  have h1 := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self A).1 hA
  obtain ⟨L, hL, -⟩ := exists_equiv_of_norm_eq A hA
  ext v : 1
  obtain ⟨w, rfl⟩ : ∃ w, A w = v := ⟨L.symm v, by rw [← hL]; simp⟩
  have := DFunLike.congr_fun h1 w
  simp only [ContinuousLinearMap.comp_apply, one_apply_eq_self] at this ⊢
  rw [this]

lemma norm_adjoint_of_norm_eq (A : E n →L[ℝ] E n) (hA : ∀ v, ‖A v‖ = ‖v‖) :
    ∀ v, ‖ContinuousLinearMap.adjoint A v‖ = ‖v‖ := by
  have h := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self (ContinuousLinearMap.adjoint A)).2
    (by simpa using comp_adjoint_of_norm_eq A hA)
  exact h

lemma fnorm_comp_of_norm_eq_right (A B : E n →L[ℝ] E n) (hB : ∀ v, ‖B v‖ = ‖v‖) :
    fnorm (A ∘L B) = fnorm A := by
  have hB' := norm_adjoint_of_norm_eq B hB
  have h1 : A ∘L B = ContinuousLinearMap.adjoint
      (ContinuousLinearMap.adjoint B ∘L ContinuousLinearMap.adjoint A) := by
    rw [ContinuousLinearMap.adjoint_comp]; simp
  rw [h1, fnorm_adjoint, fnorm_comp_of_norm_eq_left _ _ hB', fnorm_adjoint]

end Adjoint

lemma fnorm_one : fnorm (1 : E n →L[ℝ] E n) = √n := by
  unfold fnorm
  congr 1
  simp

/-! ### Rotations -/

namespace IsRotation

lemma norm_apply {R : E n →L[ℝ] E n} (h : IsRotation R) (v : E n) : ‖R v‖ = ‖v‖ := h.1 v

lemma opNorm_le {R : E n →L[ℝ] E n} (h : IsRotation R) : ‖R‖ ≤ 1 :=
  R.opNorm_le_bound zero_le_one fun v => by simp [h.1 v]

lemma one : IsRotation (1 : E n →L[ℝ] E n) :=
  ⟨fun v => by simp, by simp⟩

lemma adjoint_comp_self {R : E n →L[ℝ] E n} (h : IsRotation R) :
    ContinuousLinearMap.adjoint R ∘L R = 1 :=
  (ContinuousLinearMap.norm_map_iff_adjoint_comp_self R).1 h.1

lemma comp_adjoint_self {R : E n →L[ℝ] E n} (h : IsRotation R) :
    R ∘L ContinuousLinearMap.adjoint R = 1 :=
  comp_adjoint_of_norm_eq R h.1

lemma adjoint_apply {R : E n →L[ℝ] E n} (h : IsRotation R) (v : E n) :
    ContinuousLinearMap.adjoint R (R v) = v := by
  simpa using DFunLike.congr_fun h.adjoint_comp_self v

lemma apply_adjoint {R : E n →L[ℝ] E n} (h : IsRotation R) (v : E n) :
    R (ContinuousLinearMap.adjoint R v) = v := by
  simpa using DFunLike.congr_fun h.comp_adjoint_self v

lemma comp {R S : E n →L[ℝ] E n} (hR : IsRotation R) (hS : IsRotation S) :
    IsRotation (R ∘L S) :=
  ⟨fun v => by simp [hR.1, hS.1], by
    have := hR.2; have := hS.2
    simp [LinearMap.det_comp, *]⟩

lemma adjoint {R : E n →L[ℝ] E n} (h : IsRotation R) :
    IsRotation (ContinuousLinearMap.adjoint R) := by
  refine ⟨norm_adjoint_of_norm_eq R h.1, ?_⟩
  have h0 : (ContinuousLinearMap.adjoint R : E n →ₗ[ℝ] E n) ∘ₗ (R : E n →ₗ[ℝ] E n) =
      LinearMap.id := LinearMap.ext fun v => h.adjoint_apply v
  have h1 := congrArg LinearMap.det h0
  rw [LinearMap.det_comp, h.2, mul_one, LinearMap.det_id] at h1
  exact h1

lemma fnorm_eq {R : E n →L[ℝ] E n} (h : IsRotation R) : fnorm R = √n := by
  have := fnorm_comp_of_norm_eq_left (1 : E n →L[ℝ] E n) R h.1
  have h2 : R ∘L (1 : E n →L[ℝ] E n) = R := ContinuousLinearMap.comp_id R
  rw [h2, fnorm_one] at this
  exact this

end IsRotation

lemma isCompact_setOf_isRotation : IsCompact {R : E n →L[ℝ] E n | IsRotation R} := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have h1 : IsClosed {R : E n →L[ℝ] E n | ∀ v, ‖R v‖ = ‖v‖} := by
      have : {R : E n →L[ℝ] E n | ∀ v, ‖R v‖ = ‖v‖} = ⋂ v, {R | ‖R v‖ = ‖v‖} := by
        ext; simp
      rw [this]
      refine isClosed_iInter fun v => isClosed_eq ?_ continuous_const
      exact continuous_norm.comp (ContinuousLinearMap.apply ℝ (E n) v).continuous
    have h2 : IsClosed {R : E n →L[ℝ] E n | LinearMap.det (R : E n →ₗ[ℝ] E n) = 1} := by
      let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      let M : (E n →L[ℝ] E n) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
        (LinearMap.toMatrix b b).toLinearMap ∘ₗ ContinuousLinearMap.coeLM ℝ
      have hM : Continuous M := LinearMap.continuous_of_finiteDimensional M
      have : {R : E n →L[ℝ] E n | LinearMap.det (R : E n →ₗ[ℝ] E n) = 1} =
          {R | (M R).det = 1} := by
        ext R; simp [M, LinearMap.det_toMatrix]
      rw [this]
      exact isClosed_eq (hM.matrix_det) continuous_const
    exact h1.inter h2
  · rw [isBounded_iff_forall_norm_le]
    exact ⟨1, fun R hR => hR.opNorm_le⟩

/-! ### Distance to `SO(n)` -/

/-- Frobenius distance of `F` to `SO(n)`. -/
noncomputable def distSO (F : E n →L[ℝ] E n) : ℝ :=
  ⨅ R : {R : E n →L[ℝ] E n // IsRotation R}, fnorm (F - R.1)

private lemma bddBelow_fnorm_sub (F : E n →L[ℝ] E n) :
    BddBelow (Set.range fun R : {R : E n →L[ℝ] E n // IsRotation R} => fnorm (F - R.1)) :=
  ⟨0, by rintro _ ⟨R, rfl⟩; exact fnorm_nonneg _⟩

lemma distSO_le (F : E n →L[ℝ] E n) {R : E n →L[ℝ] E n} (hR : IsRotation R) :
    distSO F ≤ fnorm (F - R) :=
  ciInf_le (bddBelow_fnorm_sub F) (⟨R, hR⟩ : {R : E n →L[ℝ] E n // IsRotation R})

lemma distSO_nonneg (F : E n →L[ℝ] E n) : 0 ≤ distSO F :=
  haveI : Nonempty {R : E n →L[ℝ] E n // IsRotation R} := ⟨⟨1, IsRotation.one⟩⟩
  le_ciInf fun _ => fnorm_nonneg _

lemma continuous_fnorm : Continuous (fnorm : (E n →L[ℝ] E n) → ℝ) := by
  unfold fnorm
  refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => ?_)
  exact (continuous_norm.comp (ContinuousLinearMap.apply ℝ (E n) _).continuous).pow 2

lemma exists_rotation_fnorm_sub_eq (F : E n →L[ℝ] E n) :
    ∃ R, IsRotation R ∧ fnorm (F - R) = distSO F := by
  obtain ⟨R, hR, hmin⟩ := isCompact_setOf_isRotation.exists_isMinOn
    ⟨1, IsRotation.one⟩
    (continuous_fnorm.comp ((continuous_const (y := F)).sub continuous_id)).continuousOn
  refine ⟨R, hR, le_antisymm ?_ (distSO_le F hR)⟩
  have : Nonempty {R : E n →L[ℝ] E n // IsRotation R} := ⟨⟨1, IsRotation.one⟩⟩
  exact le_ciInf fun S => hmin S.2

lemma distSO_rotation {R : E n →L[ℝ] E n} (hR : IsRotation R) : distSO R = 0 :=
  le_antisymm (by simpa using distSO_le R hR) (distSO_nonneg _)

lemma distSO_le_fnorm_sub_one (F : E n →L[ℝ] E n) : distSO F ≤ fnorm (F - 1) :=
  distSO_le F IsRotation.one

lemma distSO_lipschitz (F G : E n →L[ℝ] E n) : |distSO F - distSO G| ≤ fnorm (F - G) := by
  have key : ∀ F G : E n →L[ℝ] E n, distSO F - distSO G ≤ fnorm (F - G) := by
    intro F G
    obtain ⟨R, hR, hRG⟩ := exists_rotation_fnorm_sub_eq G
    have h1 := distSO_le F hR
    have h2 : fnorm (F - R) ≤ fnorm (F - G) + fnorm (G - R) := by
      have := fnorm_add_le (F - G) (G - R)
      simpa using this
    linarith
  rw [abs_le]
  refine ⟨?_, key F G⟩
  have := key G F
  rw [← fnorm_neg (F - G), neg_sub]; linarith

lemma continuous_distSO : Continuous (distSO : (E n →L[ℝ] E n) → ℝ) := by
  refine LipschitzWith.continuous (K := Real.toNNReal (√n))
    (LipschitzWith.of_dist_le_mul fun F G => ?_)
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  exact (distSO_lipschitz F G).trans (fnorm_le_sqrt_mul_opNorm _)

lemma abs_fnorm_sub_sqrt_le (F : E n →L[ℝ] E n) : |fnorm F - √n| ≤ distSO F := by
  obtain ⟨R, hR, h⟩ := exists_rotation_fnorm_sub_eq F
  rw [← h, ← hR.fnorm_eq]
  exact abs_fnorm_sub_fnorm_le _ _

lemma fnorm_le_distSO_add (F : E n →L[ℝ] E n) : fnorm F ≤ distSO F + √n := by
  have := (abs_le.1 (abs_fnorm_sub_sqrt_le F)).2
  linarith

lemma abs_fnorm_sq_sub_le (F : E n →L[ℝ] E n) :
    |fnorm F ^ 2 - n| ≤ (fnorm F + √n) * distSO F := by
  have h : fnorm F ^ 2 - n = (fnorm F - √n) * (fnorm F + √n) := by
    have := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
    nlinarith
  have hpos : 0 ≤ fnorm F + √n := by have := fnorm_nonneg F; positivity
  rw [h, abs_mul, abs_of_nonneg hpos, mul_comm]
  exact mul_le_mul_of_nonneg_left (abs_fnorm_sub_sqrt_le F) hpos

lemma distSO_comp_left_le {R : E n →L[ℝ] E n} (hR : IsRotation R) (F : E n →L[ℝ] E n) :
    distSO (R ∘L F) ≤ distSO F := by
  obtain ⟨S, hS, h⟩ := exists_rotation_fnorm_sub_eq F
  refine (distSO_le _ (hR.comp hS)).trans (le_of_eq ?_)
  rw [← ContinuousLinearMap.comp_sub, fnorm_comp_of_norm_eq_left _ _ hR.1, h]

lemma distSO_comp_right_le {R : E n →L[ℝ] E n} (hR : IsRotation R) (F : E n →L[ℝ] E n) :
    distSO (F ∘L R) ≤ distSO F := by
  obtain ⟨S, hS, h⟩ := exists_rotation_fnorm_sub_eq F
  refine (distSO_le _ (hS.comp hR)).trans (le_of_eq ?_)
  rw [← ContinuousLinearMap.sub_comp, fnorm_comp_of_norm_eq_right _ _ hR.1, h]

lemma distSO_comp_left {R : E n →L[ℝ] E n} (hR : IsRotation R) (F : E n →L[ℝ] E n) :
    distSO (R ∘L F) = distSO F := by
  refine le_antisymm (distSO_comp_left_le hR F) ?_
  have := distSO_comp_left_le hR.adjoint (R ∘L F)
  rw [← ContinuousLinearMap.comp_assoc, hR.adjoint_comp_self] at this
  have e : (1 : E n →L[ℝ] E n) ∘L F = F := ContinuousLinearMap.id_comp F
  rwa [e] at this

lemma distSO_comp_right {R : E n →L[ℝ] E n} (hR : IsRotation R) (F : E n →L[ℝ] E n) :
    distSO (F ∘L R) = distSO F := by
  refine le_antisymm (distSO_comp_right_le hR F) ?_
  have := distSO_comp_right_le hR.adjoint (F ∘L R)
  rw [ContinuousLinearMap.comp_assoc, hR.comp_adjoint_self] at this
  have e : F ∘L (1 : E n →L[ℝ] E n) = F := ContinuousLinearMap.comp_id F
  rwa [e] at this

/-- Pointwise linearization estimate. -/
theorem fnorm_add_adjoint_sub_le (F : E n →L[ℝ] E n) :
    fnorm (F + ContinuousLinearMap.adjoint F - (2 : ℝ) • (1 : E n →L[ℝ] E n)) ≤
      2 * distSO F + 4 * fnorm (F - 1) ^ 2 := by
  obtain ⟨R, hR, hd⟩ := exists_rotation_fnorm_sub_eq F
  have hid : F + ContinuousLinearMap.adjoint F - (2 : ℝ) • (1 : E n →L[ℝ] E n) =
      ((F - R) + ContinuousLinearMap.adjoint (F - R)) -
        (ContinuousLinearMap.adjoint (R - 1) ∘L (R - 1)) := by
    ext v : 1
    have := hR.adjoint_apply v
    have h1 : ContinuousLinearMap.adjoint (1 : E n →L[ℝ] E n) = 1 := by
      ext w : 1
      apply ext_inner_left ℝ
      intro u
      rw [ContinuousLinearMap.adjoint_inner_right]; simp
    simp [this, two_smul, map_sub, h1]
    abel
  have h1 : fnorm (ContinuousLinearMap.adjoint (R - 1) ∘L (R - 1)) ≤ fnorm (R - 1) ^ 2 := by
    refine (fnorm_comp_le _ _).trans ?_
    rw [fnorm_adjoint, sq]
  have h2 : fnorm (R - 1) ≤ 2 * fnorm (F - 1) := by
    have a : fnorm (R - 1) ≤ fnorm (R - F) + fnorm (F - 1) := by
      have := fnorm_add_le (R - F) (F - 1); simpa using this
    have b : fnorm (R - F) = distSO F := by rw [← hd, ← fnorm_neg]; simp
    have := distSO_le_fnorm_sub_one F
    linarith
  have h3 : fnorm (R - 1) ^ 2 ≤ 4 * fnorm (F - 1) ^ 2 := by
    have := pow_le_pow_left₀ (fnorm_nonneg _) h2 2
    nlinarith
  rw [hid]
  calc _ ≤ fnorm ((F - R) + ContinuousLinearMap.adjoint (F - R)) +
        fnorm (ContinuousLinearMap.adjoint (R - 1) ∘L (R - 1)) := fnorm_sub_le _ _
    _ ≤ (fnorm (F - R) + fnorm (ContinuousLinearMap.adjoint (F - R))) +
        fnorm (ContinuousLinearMap.adjoint (R - 1) ∘L (R - 1)) := by
        gcongr; exact fnorm_add_le _ _
    _ ≤ _ := by rw [fnorm_adjoint, hd]; linarith

end Rigidity
