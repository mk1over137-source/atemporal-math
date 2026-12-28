-- Modified for the FCC project. Lean 4.37 compatibility and proof or lint changes.
/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.HarmonicRigidityAux
import Rigidity.KornCube
import Rigidity.CubeQ

/-!
# Harmonic rigidity lemma (Lemma 3.6, `propFJMinteriorharm`)

Second half: from the oscillation bound `‖Dw - Dw(0)‖ ≲ δ^{1/2}` on `(-5/4,5/4)ⁿ` we pass to a
rotation, linearize (`fnorm_add_adjoint_sub_le`), apply the sup-norm Korn inequality
`Korn.korn_cube`, the interior Hessian estimate, and conclude.

The code was written by Claude Opus 5.5 and Claude Sonnet 5.5 (Anthropic), under the guidance
of the author.
-/

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff

noncomputable section

namespace Rigidity
namespace Harmonic

open Rigidity.Mollifier Rigidity.BabyKorn

variable {n : ℕ}

/-- The first constant: `‖Dw - Dw(0)‖ ≤ C₁ δ^{1/2}` on `(-5/4,5/4)ⁿ`. -/
def L0 (n : ℕ) : ℝ := 1 + Real.sqrt n * 4 ^ n

/-- Coefficient in the integral bound on the squared Hessian over the cube of radius 3/2. -/
def cT0 (n : ℕ) : ℝ := lapBound n / 2 * (supConst n (1 / 8) * L0 n + Real.sqrt n)

/-- Coefficient for the interior pointwise bound on the squared Hessian. -/
def Bc (n : ℕ) : ℝ := n ^ 3 * hessSupConst n * cT0 n

/-- Constant in the square-root oscillation estimate for the derivative. -/
def C1 (n : ℕ) : ℝ := n ^ 2 * Real.sqrt (Bc n) * (n * (5 / 4))

lemma cT0_nonneg [NeZero n] : 0 ≤ cT0 n := by
  have := lapBound_nonneg n
  have := supConst_nonneg (n := n) (1 / 8) (by norm_num)
  unfold cT0 L0; positivity

lemma Bc_nonneg [NeZero n] : 0 ≤ Bc n := by
  have := hessSupConst_nonneg (n := n)
  have := cT0_nonneg (n := n)
  unfold Bc; positivity

lemma C1_nonneg : 0 ≤ C1 n := by unfold C1; positivity

/-- The "symmetrized deviation" `B + Bᵀ - 2` with `B = Rᵀ F`. -/
def symPart (R F : E n →L[ℝ] E n) : E n →L[ℝ] E n :=
  (ContinuousLinearMap.adjoint R ∘L F) +
    ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint R ∘L F)
    - (2 : ℝ) • (1 : E n →L[ℝ] E n)

/-- Pointwise linearization (notes, eq. `eqsonlinear`) with the rotation `R` fixed:
`‖Rᵀ F + (Rᵀ F)ᵀ - 2‖ ≤ 2 dist(F,SO) + 4 ‖F - R‖²`. -/
lemma fnorm_symPart_le {R : E n →L[ℝ] E n} (hR : IsRotation R) (F : E n →L[ℝ] E n) :
    fnorm (symPart R F) ≤ 2 * distSO F + 4 * fnorm (F - R) ^ 2 := by
  have hRa : IsRotation (ContinuousLinearMap.adjoint R) := hR.adjoint
  have h1 : ContinuousLinearMap.adjoint R ∘L F - 1 = ContinuousLinearMap.adjoint R ∘L (F - R) := by
    rw [ContinuousLinearMap.comp_sub, hR.adjoint_comp_self]
  have h2 : fnorm (ContinuousLinearMap.adjoint R ∘L F - 1) = fnorm (F - R) := by
    rw [h1]; exact fnorm_comp_of_norm_eq_left _ _ hRa.1
  have h3 : distSO (ContinuousLinearMap.adjoint R ∘L F) = distSO F := distSO_comp_left hRa F
  have := fnorm_add_adjoint_sub_le (ContinuousLinearMap.adjoint R ∘L F)
  rw [h3, h2] at this
  exact this

lemma harmonicOnNhd_finset_sum {ι : Type*} (s : Finset ι) {c : ι → ℝ} {f : ι → E n → ℝ}
    {U : Set (E n)} (h : ∀ k ∈ s, InnerProductSpace.HarmonicOnNhd (f k) U) :
    InnerProductSpace.HarmonicOnNhd (fun x => ∑ k ∈ s, c k * f k x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact ((h a (Finset.mem_insert_self a s)).const_smul (c := c a)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

lemma harmonicOnNhd_inner {Φ : E n → (E n →L[ℝ] E n)} {U : Set (E n)} (hΦ : HarmMat Φ U)
    (v : E n) (j : Fin n) :
    InnerProductSpace.HarmonicOnNhd (fun x => inner ℝ v (Φ x (e j))) U := by
  have := harmonicOnNhd_finset_sum (Finset.univ : Finset (Fin n)) (c := fun k => v k)
    (f := fun k x => Φ x (e j) k) (U := U) (fun k _ => hΦ k j)
  have hfun : (fun x => inner ℝ v (Φ x (e j))) = fun x => ∑ k, v k * Φ x (e j) k := by
    funext x
    simp [PiLp.inner_apply, mul_comm]
  rw [hfun]
  exact this

lemma coord_eq (u : E n) (i : Fin n) : u i = inner ℝ (e i) u := by
  simp [e, EuclideanSpace.inner_single_left]

lemma symPart_entry (R F : E n →L[ℝ] E n) (i j : Fin n) :
    symPart R F (e j) i = inner ℝ (R (e i)) (F (e j)) + inner ℝ (R (e j)) (F (e i)) -
      2 * (e j : E n) i := by
  have h1 : ∀ i j, (ContinuousLinearMap.adjoint R (F (e j))) i = inner ℝ (R (e i)) (F (e j)) := by
    intro i j
    rw [coord_eq, ContinuousLinearMap.adjoint_inner_right]
  have h2 : (ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint R ∘L F) (e j)) i =
      inner ℝ (R (e j)) (F (e i)) := by
    rw [coord_eq, ContinuousLinearMap.adjoint_inner_right, real_inner_comm, ← coord_eq,
      ContinuousLinearMap.comp_apply, h1]
  simp only [symPart, sub_apply, add_apply,
    PiLp.sub_apply, PiLp.add_apply, ContinuousLinearMap.comp_apply, h1, h2,
    smul_apply, one_apply_eq_self, PiLp.smul_apply, smul_eq_mul]

lemma harmMat_symPart {Φ : E n → (E n →L[ℝ] E n)} {U : Set (E n)} (hΦ : HarmMat Φ U)
    (R : E n →L[ℝ] E n) : HarmMat (fun x => symPart R (Φ x)) U := by
  intro i j
  have hfun : (fun x => symPart R (Φ x) (e j) i) = fun x =>
      (inner ℝ (R (e i)) (Φ x (e j)) + inner ℝ (R (e j)) (Φ x (e i))) - 2 * (e j : E n) i := by
    funext x; exact symPart_entry R (Φ x) i j
  rw [hfun]
  exact ((harmonicOnNhd_inner hΦ _ _).add (harmonicOnNhd_inner hΦ _ _)).sub
    (InnerProductSpace.harmonicOnNhd_const _)

lemma continuous_symPart (R : E n →L[ℝ] E n) : Continuous (symPart R) := by
  unfold symPart
  have h1 : Continuous fun F : E n →L[ℝ] E n => ContinuousLinearMap.adjoint R ∘L F :=
    (ContinuousLinearMap.compL ℝ (E n) (E n) (E n) (ContinuousLinearMap.adjoint R)).continuous
  have h2 : Continuous fun F : E n →L[ℝ] E n =>
      ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint R ∘L F) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E n) (F := E n)).continuous.comp h1
  exact (h1.add h2).sub continuous_const

section Stage1

variable {w : E n → E n}
  (hw : ∀ i, InnerProductSpace.HarmonicOnNhd (comp w i) (cube (0 : E n) 2))
  (hF : IntegrableOn (fun x => fnorm (fderiv ℝ w x)) (cube (0 : E n) 2))

include hw hF

/-- Oscillation of `Dw` on `(-5/4, 5/4)ⁿ` is `≲ δ^{1/2}`. -/
lemma fnorm_fderiv_sub_le_sqrt [NeZero n] (hδ : delta w ≤ 1) {y : E n}
    (hy : y ∈ cube (0 : E n) (5 / 4)) :
    fnorm (fderiv ℝ w y - fderiv ℝ w 0) ≤ C1 n * Real.sqrt (delta w) := by
  have hδ0 : 0 ≤ delta w := delta_nonneg
  have hL := integral_fnorm_le hw hF
  have hT := integral_Hsq_le hw hF
  have hK := supConst_nonneg (n := n) (1 / 8) (by norm_num)
  have hLnn : 0 ≤ ∫ x in cube (0 : E n) 2, fnorm (fderiv ℝ w x) :=
    setIntegral_nonneg (isOpen_cube _ _).measurableSet fun _ _ => fnorm_nonneg _
  have hT' : ∫ x in cube (0 : E n) (3 / 2), Hsq w x ≤ cT0 n * delta w := by
    refine hT.trans ?_
    unfold cT0
    have hL0 : ∫ x in cube (0 : E n) 2, fnorm (fderiv ℝ w x) ≤ L0 n := by
      unfold L0
      nlinarith
    have : supConst n (1 / 8) * (∫ x in cube (0 : E n) 2, fnorm (fderiv ℝ w x)) ≤
        supConst n (1 / 8) * L0 n := mul_le_mul_of_nonneg_left hL0 hK
    have hl := lapBound_nonneg n
    calc lapBound n / 2 * ((supConst n (1 / 8) * (∫ x in cube (0 : E n) 2, fnorm (fderiv ℝ w x))
          + Real.sqrt n) * delta w)
        ≤ lapBound n / 2 * ((supConst n (1 / 8) * L0 n + Real.sqrt n) * delta w) := by
          gcongr
      _ = _ := by ring
  have hB : ∀ z ∈ cube (0 : E n) (5 / 4), Hsq w z ≤ Bc n * delta w := by
    intro z hz
    refine (Hsq_le_integral hw hz).trans ?_
    unfold Bc
    have := hessSupConst_nonneg (n := n)
    calc (n : ℝ) ^ 3 * hessSupConst n * ∫ x in cube (0 : E n) (3 / 2), Hsq w x
        ≤ n ^ 3 * hessSupConst n * (cT0 n * delta w) := by gcongr
      _ = _ := by ring
  have h0 : (0 : E n) ∈ cube (0 : E n) (5 / 4) := fun i => by simp
  have hosc := fnorm_fderiv_sub_le hw (convex_cube (0 : E n) (5 / 4))
    (cube_mono _ (by norm_num)) hB hy h0
  refine hosc.trans ?_
  have hnorm : ‖y - 0‖ ≤ n * (5 / 4) := by
    rw [sub_zero]
    exact norm_le_of_forall_abs_le y (by norm_num) (fun i => by simpa using (hy i).le)
  rw [Real.sqrt_mul Bc_nonneg]
  unfold C1
  have := Real.sqrt_nonneg (Bc n)
  have := Real.sqrt_nonneg (delta w)
  calc (n : ℝ) ^ 2 * (Real.sqrt (Bc n) * Real.sqrt (delta w)) * ‖y - 0‖
      ≤ n ^ 2 * (Real.sqrt (Bc n) * Real.sqrt (delta w)) * (n * (5 / 4)) := by gcongr
    _ = _ := by ring

/-- Bound on the central derivative distance to rotations in units of the square-root error. -/
def C2 (n : ℕ) : ℝ := (5 / 2) ^ n * C1 n + 1

omit hw hF in
lemma volume_c5 : (volume.real (cube (0 : E n) (5 / 4))) = (5 / 2) ^ n := by
  rw [Measure.real, volume_cube_toReal _ (by norm_num)]
  norm_num

/-- `dist(Dw(0), SO(n)) ≲ δ^{1/2}`. -/
lemma distSO_A_le [NeZero n] (hδ : delta w ≤ 1) :
    distSO (fderiv ℝ w 0) ≤ C2 n * Real.sqrt (delta w) := by
  have hδ0 : 0 ≤ delta w := delta_nonneg
  have hd := integrableOn_distSO_fderiv hw hF
  set s := Real.sqrt (delta w) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = delta w := Real.sq_sqrt hδ0
  have hs1 : s ≤ 1 := by
    rw [hs]; exact Real.sqrt_le_one.2 hδ
  have hδs : delta w ≤ s := by nlinarith
  have hsub : cube (0 : E n) (5 / 4) ⊆ cube (0 : E n) 2 := cube_mono _ (by norm_num)
  have hC1 := C1_nonneg (n := n)
  have key : ∀ y ∈ cube (0 : E n) (5 / 4),
      distSO (fderiv ℝ w 0) ≤ C1 n * s + distSO (fderiv ℝ w y) := by
    intro y hy
    have h1 := fnorm_fderiv_sub_le_sqrt hw hF hδ hy
    have h2 := distSO_lipschitz (fderiv ℝ w 0) (fderiv ℝ w y)
    have h3 : fnorm (fderiv ℝ w 0 - fderiv ℝ w y) = fnorm (fderiv ℝ w y - fderiv ℝ w 0) := by
      rw [← neg_sub, fnorm_neg]
    rw [h3] at h2
    have := (abs_le.1 h2).2
    linarith
  have hfin : volume (cube (0 : E n) (5 / 4)) ≠ ⊤ := by
    rw [volume_cube]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hint : IntegrableOn (fun y => C1 n * s + distSO (fderiv ℝ w y)) (cube (0 : E n) (5 / 4)) :=
    (integrableOn_const hfin).add (hd.mono_set hsub)
  have hmono := setIntegral_mono_on (integrableOn_const hfin) hint
    (isOpen_cube _ _).measurableSet key
  have hcst : IntegrableOn (fun _ : E n => C1 n * s) (cube (0 : E n) (5 / 4)) :=
    integrableOn_const hfin
  have hadd : ∫ x in cube (0 : E n) (5 / 4), (C1 n * s + distSO (fderiv ℝ w x)) =
      (5 / 2) ^ n * (C1 n * s) + ∫ x in cube (0 : E n) (5 / 4), distSO (fderiv ℝ w x) := by
    rw [integral_add hcst (hd.mono_set hsub), setIntegral_const, volume_c5, smul_eq_mul]
  rw [setIntegral_const, volume_c5, smul_eq_mul, hadd] at hmono
  have hdel : ∫ y in cube (0 : E n) (5 / 4), distSO (fderiv ℝ w y) ≤ delta w :=
    setIntegral_mono_set hd (Eventually.of_forall fun x => distSO_nonneg _)
      (Eventually.of_forall hsub)
  have hv : (1 : ℝ) ≤ (5 / 2) ^ n := one_le_pow₀ (by norm_num)
  have hA := distSO_nonneg (fderiv ℝ w 0)
  unfold C2
  nlinarith

/-- Uniform square-root error constant for approximation by one rotation. -/
def C3 (n : ℕ) : ℝ := C1 n + C2 n

lemma exists_rotation_close [NeZero n] (hδ : delta w ≤ 1) :
    ∃ R : E n →L[ℝ] E n, IsRotation R ∧
      ∀ y ∈ cube (0 : E n) (5 / 4), fnorm (fderiv ℝ w y - R) ≤ C3 n * Real.sqrt (delta w) := by
  obtain ⟨R, hR, hRe⟩ := exists_rotation_fnorm_sub_eq (fderiv ℝ w 0)
  refine ⟨R, hR, fun y hy => ?_⟩
  have h1 := fnorm_fderiv_sub_le_sqrt hw hF hδ hy
  have h2 := distSO_A_le hw hF hδ
  have : fderiv ℝ w y - R = (fderiv ℝ w y - fderiv ℝ w 0) + (fderiv ℝ w 0 - R) := by abel
  rw [this]
  refine (fnorm_add_le _ _).trans ?_
  unfold C3
  rw [hRe] at *
  nlinarith

/-- Constant in the interior supremum estimate for the symmetrized deviation. -/
def C4 (n : ℕ) : ℝ := supConst n (1 / 4) * (2 + 4 * C3 n ^ 2 * (5 / 2) ^ n)

/-- Sup bound for the symmetrized deviation on `(-1,1)ⁿ`. -/
lemma fnorm_symPart_le_delta [NeZero n] {R : E n →L[ℝ] E n}
    (hR : IsRotation R)
    (hclose : ∀ y ∈ cube (0 : E n) (5 / 4), fnorm (fderiv ℝ w y - R) ≤ C3 n * Real.sqrt (delta w))
    {z : E n} (hz : z ∈ cube (0 : E n) 1) :
    fnorm (symPart R (fderiv ℝ w z)) ≤ C4 n * delta w := by
  have hU := isOpen_cube (0 : E n) 2
  have hδ0 : 0 ≤ delta w := delta_nonneg
  have hd := integrableOn_distSO_fderiv hw hF
  set s := Real.sqrt (delta w) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = delta w := Real.sq_sqrt hδ0
  have hsub5 : cube (0 : E n) (5 / 4) ⊆ cube (0 : E n) 2 := cube_mono _ (by norm_num)
  have hsubz : cube z (1 / 4) ⊆ cube (0 : E n) (5 / 4) :=
    cube_subset_cube_of_mem hz (by norm_num)
  have hsubz2 : cube z (1 / 4) ⊆ cube (0 : E n) 2 := hsubz.trans hsub5
  set G : E n → (E n →L[ℝ] E n) := fun x => symPart R (fderiv ℝ w x) with hG
  have hGharm : HarmMat G (cube (0 : E n) 2) := harmMat_symPart (harmMat_fderiv hU hw) R
  have hGc : ContinuousOn (fun x => fnorm (G x)) (cube (0 : E n) 2) :=
    continuous_fnorm.comp_continuousOn
      ((continuous_symPart R).comp_continuousOn (continuousOn_fderiv hU hw))
  have hcsub : ccube (0 : E n) (5 / 4) ⊆ cube (0 : E n) 2 := fun x hx i => by
    have := hx i
    simp only [PiLp.zero_apply, sub_zero] at this ⊢
    linarith
  have hGint5 : IntegrableOn (fun x => fnorm (G x)) (cube (0 : E n) (5 / 4)) :=
    ((hGc.mono hcsub).integrableOn_compact (isCompact_ccube _ _)).mono_set (cube_subset_ccube _ _)
  have h1 := fnorm_le_integral (Φ := G) (y := z) (r := 1 / 4) (by norm_num)
    (fun i j => (hGharm i j).mono hsubz2) (hGint5.mono_set hsubz)
  have hfin : volume (cube (0 : E n) (5 / 4)) ≠ ⊤ := by
    rw [volume_cube]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hpt : ∀ x ∈ cube (0 : E n) (5 / 4),
      fnorm (G x) ≤ 2 * distSO (fderiv ℝ w x) + 4 * (C3 n * s) ^ 2 := by
    intro x hx
    refine (fnorm_symPart_le hR _).trans ?_
    have := hclose x hx
    have h0 := fnorm_nonneg (fderiv ℝ w x - R)
    gcongr
  have hcst : IntegrableOn (fun _ : E n => 4 * (C3 n * s) ^ 2) (cube (0 : E n) (5 / 4)) :=
    integrableOn_const hfin
  have hd5 : IntegrableOn (fun x => distSO (fderiv ℝ w x)) (cube (0 : E n) (5 / 4)) :=
    hd.mono_set hsub5
  have hdel : ∫ x in cube (0 : E n) (5 / 4), distSO (fderiv ℝ w x) ≤ delta w :=
    setIntegral_mono_set hd (Eventually.of_forall fun x => distSO_nonneg _)
      (Eventually.of_forall hsub5)
  have e1 : ∫ x in cube (0 : E n) (5 / 4), (2 * distSO (fderiv ℝ w x) + 4 * (C3 n * s) ^ 2) =
      2 * (∫ x in cube (0 : E n) (5 / 4), distSO (fderiv ℝ w x)) +
        4 * (C3 n * s) ^ 2 * (5 / 2) ^ n := by
    rw [integral_add (hd5.const_mul 2) hcst]
    rw [integral_const_mul, setIntegral_const, volume_c5,
      smul_eq_mul]
    ring
  have hI5 : ∫ x in cube (0 : E n) (5 / 4), fnorm (G x) ≤
      2 * delta w + 4 * (C3 n * s) ^ 2 * (5 / 2) ^ n := by
    have := setIntegral_mono_on hGint5 (by exact (hd5.const_mul 2).add hcst)
      (isOpen_cube _ _).measurableSet hpt
    rw [e1] at this
    linarith
  have hI : ∫ x in cube z (1 / 4), fnorm (G x) ≤ ∫ x in cube (0 : E n) (5 / 4), fnorm (G x) :=
    setIntegral_mono_set hGint5 (Eventually.of_forall fun x => fnorm_nonneg _)
      (Eventually.of_forall hsubz)
  have hK := supConst_nonneg (n := n) (1 / 4) (by norm_num)
  refine h1.trans ?_
  unfold C4
  have e : 4 * (C3 n * s) ^ 2 * (5 / 2) ^ n = 4 * C3 n ^ 2 * (5 / 2) ^ n * delta w := by
    rw [← hss]; ring
  calc supConst n (1 / 4) * ∫ x in cube z (1 / 4), fnorm (G x)
      ≤ supConst n (1 / 4) * (2 * delta w + 4 * C3 n ^ 2 * (5 / 2) ^ n * delta w) :=
        mul_le_mul_of_nonneg_left (hI.trans (hI5.trans (by rw [e]))) hK
    _ = _ := by ring

end Stage1

section Korn

variable {w : E n → E n}

/-- **Affine approximation** (Lemma 2.7 applied to `Rᵀw - x` on `(-1,1)ⁿ`). -/
lemma korn_affine
    (hw : ∀ i, InnerProductSpace.HarmonicOnNhd (comp w i) (cube (0 : E n) 2))
    {R : E n →L[ℝ] E n} (hR : IsRotation R) {Γ : ℝ}
    (hΓ : ∀ z ∈ cube (0 : E n) 1, fnorm (symPart R (fderiv ℝ w z)) ≤ Γ) :
    ∃ (ℓ : E n →L[ℝ] E n) (b : E n), ∀ z ∈ cube (0 : E n) 1,
      ‖w z - (R (ℓ z) + b)‖ ≤ 10 * (n : ℝ) ^ 5 * Γ := by
  have hU := isOpen_cube (0 : E n) 2
  set c0 : E n := cubeCenter n 2 with hc0
  set v : E n → E n := fun y => ContinuousLinearMap.adjoint R (w y) - y with hv
  set u : E n → E n := fun x => v (x - c0) with hu
  have hQ : Korn.Q n 2 = cube c0 1 := by
    rw [Korn.Q_eq_cube]; norm_num; rfl
  have hmemU : ∀ x ∈ closure (Korn.Q n 2), x - c0 ∈ cube (0 : E n) 2 := by
    intro x hx i
    have := closure_cube_subset c0 1 (hQ ▸ hx) i
    simp only [PiLp.sub_apply, PiLp.zero_apply, sub_zero]
    linarith
  have hvd : ∀ y ∈ cube (0 : E n) 2, HasFDerivAt v
      ((ContinuousLinearMap.adjoint R).comp (fderiv ℝ w y) - ContinuousLinearMap.id ℝ (E n)) y := by
    intro y hy
    exact ((ContinuousLinearMap.adjoint R).hasFDerivAt.comp y
      (differentiableAt_of_comp hU hw hy).hasFDerivAt).sub (hasFDerivAt_id y)
  have hud : ∀ x, x - c0 ∈ cube (0 : E n) 2 → HasFDerivAt u
      ((ContinuousLinearMap.adjoint R).comp (fderiv ℝ w (x - c0)) -
        ContinuousLinearMap.id ℝ (E n)) x := by
    intro x hx
    have := (hvd _ hx).comp x ((hasFDerivAt_id x).sub_const c0)
    rw [ContinuousLinearMap.comp_id] at this
    exact this
  have hcd : ContDiffOn ℝ 1 u (closure (Korn.Q n 2)) := by
    intro x hx
    refine ContDiffAt.contDiffWithinAt ?_
    have hx' := hmemU x hx
    have h1 : ContDiffAt ℝ 1 v (x - c0) := by
      have hw' := (contDiffAt_of_comp hU hw hx').of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
      exact (((ContinuousLinearMap.adjoint R).contDiff.contDiffAt).comp _ hw').sub contDiffAt_id
    have g : ContDiffAt ℝ 1 (fun x : E n => x - c0) x := contDiffAt_id.sub contDiffAt_const
    have := h1.comp x g
    exact this
  have hδ : ∀ x ∈ Korn.Q n 2, ‖fderiv ℝ u x + ContinuousLinearMap.adjoint (fderiv ℝ u x)‖ ≤ Γ := by
    intro x hx
    have hx' : x - c0 ∈ cube (0 : E n) 2 := hmemU x (subset_closure hx)
    have hzc : x - c0 ∈ cube (0 : E n) 1 := by
      intro i
      have := (hQ ▸ hx : x ∈ cube c0 1) i
      simpa using this
    rw [(hud x hx').fderiv]
    have e : ((ContinuousLinearMap.adjoint R).comp (fderiv ℝ w (x - c0)) -
          ContinuousLinearMap.id ℝ (E n)) +
        ContinuousLinearMap.adjoint ((ContinuousLinearMap.adjoint R).comp (fderiv ℝ w (x - c0)) -
          ContinuousLinearMap.id ℝ (E n)) = symPart R (fderiv ℝ w (x - c0)) := by
      simp only [symPart, map_sub, ContinuousLinearMap.adjoint_id]
      ext v
      simp
      ring
    rw [e]
    exact (opNorm_le_fnorm _).trans (hΓ _ hzc)
  obtain ⟨A', b', -, hA⟩ := Korn.korn_cube (u := u) (δ := Γ) (r := 2) (by norm_num) hcd hδ
  refine ⟨ContinuousLinearMap.id ℝ (E n) + A', R (A' c0 + b'), fun z hz => ?_⟩
  have hx : z + c0 ∈ Korn.Q n 2 := by
    rw [hQ]; intro i; simpa using hz i
  have h1 := hA (z + c0) hx
  have e1 : u (z + c0) = ContinuousLinearMap.adjoint R (w z) - z := by
    simp [hu, hv]
  have e2 : w z - (R ((ContinuousLinearMap.id ℝ (E n) + A') z) + R (A' c0 + b')) =
      R (u (z + c0) - (A' (z + c0) + b')) := by
    simp only [e1, map_sub, map_add, hR.apply_adjoint, add_apply,
      ContinuousLinearMap.id_apply]
    abel
  rw [e2, hR.norm_apply]
  refine h1.trans (le_of_eq ?_)
  ring

/-- Average of a function bounded by `K` is bounded by `K`. -/
lemma setAverage_le_of_le {s : Set (E n)} (hs : MeasurableSet s) (h0 : volume s ≠ 0)
    (htop : volume s ≠ ⊤) {f : E n → ℝ} {K : ℝ} (hf : IntegrableOn f s)
    (h : ∀ x ∈ s, f x ≤ K) : ⨍ x in s, f x ≤ K := by
  rw [setAverage_eq, smul_eq_mul]
  have hpos : 0 < volume.real s := ENNReal.toReal_pos h0 htop
  have := setIntegral_mono_on hf (integrableOn_const htop) hs h
  rw [setIntegral_const, smul_eq_mul] at this
  calc (volume.real s)⁻¹ * ∫ x in s, f x ≤ (volume.real s)⁻¹ * (volume.real s * K) :=
        mul_le_mul_of_nonneg_left this (inv_nonneg.2 hpos.le)
    _ = K := by field_simp

/-- **Hessian bound from an affine approximation** (interior estimate for harmonic functions):
if `‖w - (M x + b)‖ ≤ K` on `(-1,1)ⁿ` then `|D²w|² ≤ (n² C K)²` on `(-1/2,1/2)ⁿ`. -/
lemma Hsq_le_of_affine [NeZero n]
    (hw : ∀ i, InnerProductSpace.HarmonicOnNhd (comp w i) (cube (0 : E n) 2))
    (M : E n →L[ℝ] E n) (b : E n) {K : ℝ}
    (h : ∀ z ∈ cube (0 : E n) 1, ‖w z - (M z + b)‖ ≤ K) {y : E n}
    (hy : y ∈ cube (0 : E n) (1 / 2)) :
    Hsq w y ≤ ((n : ℝ) ^ 2 * (hessConst n * K)) ^ 2 := by
  have hU := isOpen_cube (0 : E n) 2
  have hK : 0 ≤ K := (norm_nonneg _).trans (h 0 (fun i => by simp))
  have hcsub : ccube (0 : E n) 1 ⊆ cube (0 : E n) 2 := fun x hx i => by
    have := hx i
    simp only [PiLp.zero_apply, sub_zero] at this ⊢
    linarith
  have hyU : y ∈ cube (0 : E n) 2 := cube_mono _ (by norm_num : (1 / 2 : ℝ) ≤ 2) hy
  have hent : ∀ i, ‖fderiv ℝ (fderiv ℝ (comp w i)) y‖ ≤ hessConst n * K := by
    intro i
    set ℓ : E n →L[ℝ] ℝ := (EuclideanSpace.proj i : E n →L[ℝ] ℝ).comp M with hℓ
    have h1 := Harmonic.norm_fderiv_fderiv_le_of_harmonic_cube (w := comp w i) (x₀ := (0 : E n))
      (r := 1) one_pos ((hw i).mono hcsub) ℓ (b i) (y := y) (by simpa using hy)
    refine h1.trans ?_
    have hcont : ContinuousOn (fun x => |comp w i x - (ℓ x + b i)|) (ccube (0 : E n) 1) := by
      have := (hw i).continuousOn.mono hcsub
      exact (this.sub (ℓ.continuous.add continuous_const).continuousOn).abs
    have hint : IntegrableOn (fun x => |comp w i x - (ℓ x + b i)|) (cube (0 : E n) 1) :=
      (hcont.integrableOn_compact (isCompact_ccube _ _)).mono_set (cube_subset_ccube _ _)
    have havg : ⨍ x in cube (0 : E n) 1, |comp w i x - (ℓ x + b i)| ≤ K := by
      refine setAverage_le_of_le (isOpen_cube _ _).measurableSet ?_ ?_ hint ?_
      · rw [volume_cube]; exact (ENNReal.pow_pos (ENNReal.ofReal_pos.2 (by norm_num)) n).ne'
      · rw [volume_cube]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
      · intro x hx
        have : comp w i x - (ℓ x + b i) = (w x - (M x + b)) i := by
          simp [comp, hℓ]
        rw [this]
        exact (abs_le_norm _ i).trans (h x hx)
    have := hessConst_nonneg n
    calc hessConst n * ((1 : ℝ) ^ 2)⁻¹ * ⨍ x in cube (0 : E n) 1, |comp w i x - (ℓ x + b i)|
        ≤ hessConst n * ((1 : ℝ) ^ 2)⁻¹ * K := by gcongr
      _ = hessConst n * K := by simp
  have hterm : ∀ i j k, (pd k (pd j (comp w i)) y) ^ 2 ≤ (hessConst n * K) ^ 2 := by
    intro i j k
    have hc2 : ContDiffAt ℝ 2 (comp w i) y :=
      ((contDiffOn_of_harmonic hU (hw i)) y hyU).contDiffAt (hU.mem_nhds hyU) |>.of_le (by simp)
    rw [pd_pd hc2]
    have h2 : |fderiv ℝ (fderiv ℝ (comp w i)) y (e k) (e j)| ≤ hessConst n * K := by
      have := ContinuousLinearMap.le_opNorm₂ (fderiv ℝ (fderiv ℝ (comp w i)) y) (e k) (e j)
      simp only [e, PiLp.norm_single, norm_one, mul_one] at this
      exact (le_trans (by simpa using this) (hent i)) |> fun h => by
        simpa [Real.norm_eq_abs] using (le_trans this (hent i))
    calc _ = |fderiv ℝ (fderiv ℝ (comp w i)) y (e k) (e j)| ^ 2 := (sq_abs _).symm
      _ ≤ _ := by gcongr
  have hsum : Hsq w y ≤ (n : ℝ) ^ 3 * (hessConst n * K) ^ 2 := by
    calc Hsq w y ≤ ∑ _i : Fin n, ∑ _j : Fin n, ∑ _k : Fin n, (hessConst n * K) ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
            hterm i j k
      _ = _ := by simp; ring
  refine hsum.trans ?_
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  have : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := pow_le_pow_right₀ hn (by norm_num)
  have h0 : 0 ≤ (hessConst n * K) ^ 2 := sq_nonneg _
  calc (n : ℝ) ^ 3 * (hessConst n * K) ^ 2 ≤ (n : ℝ) ^ 4 * (hessConst n * K) ^ 2 := by gcongr
    _ = _ := by ring

end Korn

section Main

variable {w : E n → E n}

/-- Final constant of the sup-norm version. -/
def Cfin (n : ℕ) : ℝ :=
  max (supConst n (1 / 8) * (1 + Real.sqrt n * 4 ^ n))
    ((n : ℝ) ^ 2 * ((n : ℝ) ^ 2 * hessConst n * (10 * (n : ℝ) ^ 5 * C4 n)) * (n * (1 / 2)))

/-- **Harmonic rigidity, sup-norm version.**  If the components of `w` are harmonic in
`(-2,2)ⁿ` and `‖Dw‖_F ∈ L¹`, then for `A = Dw(0)` (or `A = 0` if `δ ≥ 1`)
`sup_{(-1/2,1/2)ⁿ} ‖Dw - A‖_F ≤ C ∫_Q dist(Dw, SO(n))`. -/
theorem harmonic_rigidity_sup [NeZero n]
    (hw : ∀ i, InnerProductSpace.HarmonicOnNhd (comp w i) (cube (0 : E n) 2))
    (hF : IntegrableOn (fun x => fnorm (fderiv ℝ w x)) (cube (0 : E n) 2)) :
    ∃ A : E n →L[ℝ] E n, ∀ x ∈ cube (0 : E n) (1 / 2),
      fnorm (fderiv ℝ w x - A) ≤ Cfin n * delta w := by
  have hδ0 : 0 ≤ delta w := delta_nonneg
  have hU := isOpen_cube (0 : E n) 2
  by_cases hδ : delta w ≤ 1
  · -- linearization case
    refine ⟨fderiv ℝ w 0, fun y hy => ?_⟩
    obtain ⟨R, hR, hclose⟩ := exists_rotation_close hw hF hδ
    have hG : ∀ z ∈ cube (0 : E n) 1, fnorm (symPart R (fderiv ℝ w z)) ≤ C4 n * delta w :=
      fun z hz => fnorm_symPart_le_delta hw hF hR hclose hz
    obtain ⟨ℓ, b, hℓ⟩ := korn_affine hw hR hG
    set K : ℝ := 10 * (n : ℝ) ^ 5 * (C4 n * delta w) with hK
    have hK0 : 0 ≤ K := by
      have : 0 ≤ C4 n := by
        unfold C4
        have := supConst_nonneg (n := n) (1 / 4) (by norm_num)
        positivity
      rw [hK]; positivity
    have hH : ∀ y ∈ cube (0 : E n) (1 / 2),
        Hsq w y ≤ ((n : ℝ) ^ 2 * (hessConst n * K)) ^ 2 := fun y hy =>
      Hsq_le_of_affine hw (R.comp ℓ) b (K := K) (fun z hz => by simpa using hℓ z hz) hy
    have h0 : (0 : E n) ∈ cube (0 : E n) (1 / 2) := fun i => by simp
    have hosc := fnorm_fderiv_sub_le hw (convex_cube (0 : E n) (1 / 2))
      (cube_mono _ (by norm_num)) hH hy h0
    rw [Real.sqrt_sq (by have := hessConst_nonneg (n := n); positivity)] at hosc
    have hnorm : ‖y - 0‖ ≤ n * (1 / 2) := by
      rw [sub_zero]
      exact norm_le_of_forall_abs_le y (by norm_num) (fun i => by simpa using (hy i).le)
    refine hosc.trans ?_
    have hc : 0 ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 * (hessConst n * K)) := by
      have := hessConst_nonneg (n := n); positivity
    calc (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 * (hessConst n * K)) * ‖y - 0‖
        ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 * (hessConst n * K)) * (n * (1 / 2)) :=
          mul_le_mul_of_nonneg_left hnorm hc
      _ = ((n : ℝ) ^ 2 * ((n : ℝ) ^ 2 * hessConst n * (10 * (n : ℝ) ^ 5 * C4 n)) *
            (n * (1 / 2))) * delta w := by rw [hK]; ring
      _ ≤ Cfin n * delta w := by
          refine mul_le_mul_of_nonneg_right (le_max_right _ _) hδ0
  · -- large `δ`
    push Not at hδ
    refine ⟨0, fun y hy => ?_⟩
    rw [sub_zero]
    have hy' : y ∈ cube (0 : E n) (15 / 8) := cube_mono _ (by norm_num) hy
    refine (fnorm_fderiv_le hw hF hy').trans ?_
    have hL := integral_fnorm_le hw hF
    have hK := supConst_nonneg (n := n) (1 / 8) (by norm_num)
    calc supConst n (1 / 8) * ∫ x in cube (0 : E n) 2, fnorm (fderiv ℝ w x)
        ≤ supConst n (1 / 8) * (delta w + Real.sqrt n * 4 ^ n) :=
          mul_le_mul_of_nonneg_left hL hK
      _ ≤ supConst n (1 / 8) * ((1 + Real.sqrt n * 4 ^ n) * delta w) := by
          refine mul_le_mul_of_nonneg_left ?_ hK
          have : 0 ≤ Real.sqrt n * 4 ^ n := by positivity
          nlinarith
      _ = supConst n (1 / 8) * (1 + Real.sqrt n * 4 ^ n) * delta w := by ring
      _ ≤ Cfin n * delta w := mul_le_mul_of_nonneg_right (le_max_left _ _) hδ0

lemma add_rpow_le_two_pow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have h1 : a + b ≤ 2 * max a b := by
    have := le_max_left a b; have := le_max_right a b; linarith
  have h2 : (a + b) ^ p ≤ (2 * max a b) ^ p :=
    Real.rpow_le_rpow (by positivity) h1 (by linarith)
  rw [Real.mul_rpow (by norm_num) (le_max_of_le_left ha)] at h2
  have h3 : (max a b) ^ p ≤ a ^ p + b ^ p := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; have := Real.rpow_nonneg ha p; linarith
    · rw [max_eq_left h]; have := Real.rpow_nonneg hb p; linarith
  calc _ ≤ _ := h2
    _ ≤ 2 ^ p * (a ^ p + b ^ p) := by gcongr

/-- **Lemma 3.6 (`propFJMinteriorharm`), `n ≥ 1` version.** -/
theorem harmonic_rigidity_pos [NeZero n] {p : ℝ} (hp : 1 ≤ p) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (w : E n → E n),
      (∀ i, InnerProductSpace.HarmonicOnNhd (fun x => w x i) (cube (0 : E n) 2)) →
      IntegrableOn (fun x => fnorm (fderiv ℝ w x) ^ p) (cube (0 : E n) 2) →
      IntegrableOn (fun x => distSO (fderiv ℝ w x) ^ p) (cube (0 : E n) 2) ∧
      ∃ A : E n →L[ℝ] E n,
        (∫ x in cube (0 : E n) (1 / 2), fnorm (fderiv ℝ w x - A) ^ p) ^ (1 / p) ≤
          c * (∫ x in cube (0 : E n) 2, distSO (fderiv ℝ w x) ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  set V : ℝ := 4 ^ n with hV
  refine ⟨Cfin n * V ^ ((p - 1) / p), by
    have : 0 ≤ Cfin n := le_trans (by
      have := supConst_nonneg (n := n) (1 / 8) (by norm_num); positivity) (le_max_left _ _)
    positivity, ?_⟩
  intro w hw hFp
  have hU := isOpen_cube (0 : E n) 2
  have hfin : volume (cube (0 : E n) 2) ≠ ⊤ := by
    rw [volume_cube]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  -- integrability of `fnorm Dw`
  have hF : IntegrableOn (fun x => fnorm (fderiv ℝ w x)) (cube (0 : E n) 2) := by
    refine integrableOn_of_integrableOn_rpow hfin hp
      ((continuousOn_fnorm_fderiv hU hw).aestronglyMeasurable hU.measurableSet) ?_
    refine hFp.congr_fun (fun x _ => ?_) hU.measurableSet
    rw [abs_of_nonneg (fnorm_nonneg _)]
  have hd := integrableOn_distSO_fderiv hw hF
  -- integrability of `dist^p`
  have hdp : IntegrableOn (fun x => distSO (fderiv ℝ w x) ^ p) (cube (0 : E n) 2) := by
    have hc : IntegrableOn (fun _ : E n => 2 ^ p * (Real.sqrt n) ^ p) (cube (0 : E n) 2) :=
      integrableOn_const hfin
    refine Integrable.mono' ((hFp.const_mul (2 ^ p)).add hc)
      (((continuousOn_distSO_fderiv hU hw).rpow_const
        (fun _ _ => Or.inr hp0.le)).aestronglyMeasurable hU.measurableSet)
      (Eventually.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs, Pi.add_apply]
    rw [abs_of_nonneg (Real.rpow_nonneg (distSO_nonneg _) _)]
    have h1 : distSO (fderiv ℝ w x) ≤ fnorm (fderiv ℝ w x) + Real.sqrt n := by
      have := distSO_le_fnorm_sub_one (fderiv ℝ w x)
      have h2 := fnorm_sub_le (fderiv ℝ w x) 1
      rw [fnorm_one] at h2
      linarith
    calc distSO (fderiv ℝ w x) ^ p ≤ (fnorm (fderiv ℝ w x) + Real.sqrt n) ^ p :=
          Real.rpow_le_rpow (distSO_nonneg _) h1 hp0.le
      _ ≤ 2 ^ p * (fnorm (fderiv ℝ w x) ^ p + Real.sqrt n ^ p) :=
          add_rpow_le_two_pow (fnorm_nonneg _) (Real.sqrt_nonneg _) hp
      _ = _ := by ring
  refine ⟨hdp, ?_⟩
  obtain ⟨A, hA⟩ := harmonic_rigidity_sup hw hF
  refine ⟨A, ?_⟩
  set J : ℝ := ∫ x in cube (0 : E n) 2, distSO (fderiv ℝ w x) ^ p with hJ
  have hJ0 : 0 ≤ J := setIntegral_nonneg hU.measurableSet fun _ _ =>
    Real.rpow_nonneg (distSO_nonneg _) _
  have hδ0 : 0 ≤ delta w := delta_nonneg
  -- Jensen
  have hjen := setIntegral_rpow_le hU.measurableSet
    (by rw [volume_cube]; exact (ENNReal.pow_pos (ENNReal.ofReal_pos.2 (by norm_num)) n).ne')
    hfin hp (f := fun x => distSO (fderiv ℝ w x)) (fun _ _ => distSO_nonneg _) hd hdp
  have hvol : (volume (cube (0 : E n) 2)).toReal = V := by
    rw [volume_cube_toReal _ (by norm_num), hV]; norm_num
  rw [hvol] at hjen
  have hV0 : 0 < V := by positivity
  have hδle : delta w ≤ V ^ ((p - 1) / p) * J ^ (1 / p) := by
    have h1 : (delta w ^ p) ^ (1 / p) ≤ (V ^ (p - 1) * J) ^ (1 / p) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hδ0 _) hjen (by positivity)
    rw [← Real.rpow_mul hδ0, mul_one_div_cancel hp0.ne', Real.rpow_one,
      Real.mul_rpow (Real.rpow_nonneg hV0.le _) hJ0, ← Real.rpow_mul hV0.le] at h1
    have e : (p - 1) / p = (p - 1) * (1 / p) := by ring
    rw [e]; exact h1
  -- the estimate on the small cube
  have hvolq : (volume.real (cube (0 : E n) (1 / 2))) = 1 := by
    rw [Measure.real, volume_cube_toReal _ (by norm_num)]; norm_num
  have hfinq : volume (cube (0 : E n) (1 / 2)) < ⊤ := by
    rw [volume_cube]; exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top
  have hint0 : 0 ≤ ∫ x in cube (0 : E n) (1 / 2), fnorm (fderiv ℝ w x - A) ^ p :=
    setIntegral_nonneg (isOpen_cube _ _).measurableSet fun _ _ =>
      Real.rpow_nonneg (fnorm_nonneg _) _
  have hCd : 0 ≤ Cfin n * delta w := by
    have : 0 ≤ Cfin n := le_trans (by
      have := supConst_nonneg (n := n) (1 / 8) (by norm_num); positivity) (le_max_left _ _)
    positivity
  have hq := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := cube (0 : E n) (1 / 2))
    (f := fun x => fnorm (fderiv ℝ w x - A) ^ p) (C := (Cfin n * delta w) ^ p) hfinq (fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (fnorm_nonneg _) _)]
      exact Real.rpow_le_rpow (fnorm_nonneg _) (hA x hx) hp0.le)
  rw [hvolq, mul_one, Real.norm_eq_abs, abs_of_nonneg hint0] at hq
  have h2 : (∫ x in cube (0 : E n) (1 / 2), fnorm (fderiv ℝ w x - A) ^ p) ^ (1 / p) ≤
      Cfin n * delta w := by
    calc _ ≤ ((Cfin n * delta w) ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow hint0 hq (by positivity)
      _ = Cfin n * delta w := by
          rw [← Real.rpow_mul hCd, mul_one_div_cancel hp0.ne', Real.rpow_one]
  refine h2.trans ?_
  have hC0 : 0 ≤ Cfin n := le_trans (by
      have := supConst_nonneg (n := n) (1 / 8) (by norm_num); positivity) (le_max_left _ _)
  calc Cfin n * delta w ≤ Cfin n * (V ^ ((p - 1) / p) * J ^ (1 / p)) :=
        mul_le_mul_of_nonneg_left hδle hC0
    _ = _ := by ring

/-- **Lemma 3.6 (harmonic rigidity, `propFJMinteriorharm`).**  Let `Q = (-2,2)ⁿ`, `q = (-1/2,1/2)ⁿ`,
`p ≥ 1`.  There is `c = c(n,p)` such that for every `w : ℝⁿ → ℝⁿ` whose components are harmonic in
`Q` and with `‖Dw‖_F ∈ L^p(Q)`, the function `dist(Dw, SO(n))^p` is integrable on `Q` and there is a
matrix `A` with
`(∫_q ‖Dw - A‖_F^p)^{1/p} ≤ c (∫_Q dist(Dw, SO(n))^p)^{1/p}`. -/
theorem harmonic_rigidity (n : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (w : E n → E n),
      (∀ i, InnerProductSpace.HarmonicOnNhd (fun x => w x i) (cube (0 : E n) 2)) →
      IntegrableOn (fun x => fnorm (fderiv ℝ w x) ^ p) (cube (0 : E n) 2) →
      IntegrableOn (fun x => distSO (fderiv ℝ w x) ^ p) (cube (0 : E n) 2) ∧
      ∃ A : E n →L[ℝ] E n,
        (∫ x in cube (0 : E n) (1 / 2), fnorm (fderiv ℝ w x - A) ^ p) ^ (1 / p) ≤
          c * (∫ x in cube (0 : E n) 2, distSO (fderiv ℝ w x) ^ p) ^ (1 / p) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hp0 : 0 < p := by linarith
    refine ⟨0, le_rfl, fun w _ _ => ?_⟩
    have hf : ∀ A : E 0 →L[ℝ] E 0, fnorm A = 0 := fun A => by simp [fnorm]
    have hd : ∀ x, distSO (fderiv ℝ w x) = 0 := fun x => le_antisymm
      ((distSO_le_fnorm_sub_one _).trans (by rw [hf])) (distSO_nonneg _)
    refine ⟨by simp [hd, Real.zero_rpow hp0.ne'], 0, ?_⟩
    simp [hf, hd, Real.zero_rpow hp0.ne', Real.zero_rpow (inv_ne_zero hp0.ne')]
  · have : NeZero n := ⟨hn.ne'⟩
    exact harmonic_rigidity_pos hp

end Main

end Harmonic
end Rigidity
