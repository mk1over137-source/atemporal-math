/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Mathlib
import Rigidity.Basic

/-!
# Shared mollifier infrastructure

Common to `Rigidity.HarmonicEstimates` (interior estimates, mean value property) and
`Rigidity.Weyl` (Weyl's lemma):

* the Laplacian as a sum of second directional derivatives (`laplacian_eq_sum`,
  `laplacian_eq_sum_fderiv`);
* the single radial bump `bump z = fb (‖z‖²)` built from `Real.smoothTransition`, its radial
  primitive `bumpPrim`, and its mass `bumpMass`;
* convolution `conv H ψ x = ∫ H y ψ (x - y)` with a smooth compactly supported kernel:
  smoothness, derivative and Laplacian of a convolution.

The code was written by Claude Sonnet 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set Filter Topology Metric
open scoped Laplacian ContDiff Convolution InnerProductSpace

noncomputable section

namespace Rigidity
namespace Mollifier

variable {n : ℕ}

local notation "𝔼" => E n

/-- The standard basis of `ℝⁿ`. -/
noncomputable abbrev eb (n : ℕ) : OrthonormalBasis (Fin n) ℝ (E n) :=
  EuclideanSpace.basisFun (Fin n) ℝ

lemma laplacian_eq_sum (g : E n → ℝ) (x : E n) :
    Laplacian.laplacian g x =
      ∑ i, fderiv ℝ (fderiv ℝ g) x (eb n i) (eb n i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g (eb n)]
  simp [iteratedFDeriv_two_apply]


/-- The Laplacian as the sum of the second partial derivatives. -/
theorem laplacian_eq_sum_fderiv {φ : 𝔼 → ℝ} (hφ : ContDiff ℝ 2 φ) (x : 𝔼) :
    (Δ φ) x = ∑ i : Fin n, fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single i 1) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ
    (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp [iteratedFDeriv_two_apply]


/-! ### The radial bump -/

/-- `F(s) = -smoothTransition(1 - s)`: increasing, `F = -1` for `s ≤ 0`, `F = 0` for `s ≥ 1`. -/
noncomputable def Fb (s : ℝ) : ℝ := -Real.smoothTransition (1 - s)

lemma Fb_contDiff : ContDiff ℝ ∞ Fb :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).neg

lemma Fb_eq_zero {s : ℝ} (h : 1 ≤ s) : Fb s = 0 := by
  simp [Fb, Real.smoothTransition.zero_of_nonpos (by linarith : 1 - s ≤ 0)]

lemma Fb_zero : Fb 0 = -1 := by simp [Fb]

lemma Fb_mono : Monotone Fb := by
  intro a b hab
  simp only [Fb, neg_le_neg_iff]
  exact Real.smoothTransition.monotone (by linarith)

/-- `f = 2 F'`. -/
noncomputable def fb (s : ℝ) : ℝ := 2 * deriv Fb s

lemma fb_contDiff : ContDiff ℝ ∞ fb := by
  unfold fb
  exact contDiff_const.mul (contDiff_infty_iff_deriv.1 Fb_contDiff).2


section Bump

variable {n : ℕ}

lemma fb_nonneg (s : ℝ) : 0 ≤ fb s := by
  unfold fb
  have := Fb_mono.deriv_nonneg (x := s)
  linarith

lemma fb_eq_zero {s : ℝ} (h : 1 < s) : fb s = 0 := by
  unfold fb
  have : deriv Fb s = 0 := by
    have : Fb =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds h] with t ht using Fb_eq_zero (le_of_lt ht)
    rw [this.deriv_eq]; simp
  rw [this]; simp

lemma exists_fb_pos : ∃ s, 0 < s ∧ s < 1 ∧ 0 < fb s := by
  obtain ⟨c, hc, hd⟩ := exists_deriv_eq_slope Fb zero_lt_one Fb_contDiff.continuous.continuousOn
    ((Fb_contDiff.differentiable (by simp)).differentiableOn)
  refine ⟨c, hc.1, hc.2, ?_⟩
  rw [Fb_eq_zero le_rfl, Fb_zero] at hd
  unfold fb
  rw [hd]; norm_num

/-- The radial bump `φ(z) = f(‖z‖²)`. -/
noncomputable def bump (z : E n) : ℝ := fb (‖z‖ ^ 2)

/-- The radial primitive `Φ(z) = F(‖z‖²)`, with `DΦ(z) = φ(z) ⟪z, ·⟫`. -/
noncomputable def bumpPrim (z : E n) : ℝ := Fb (‖z‖ ^ 2)

lemma bump_contDiff : ContDiff ℝ ∞ (bump : E n → ℝ) :=
  fb_contDiff.comp (contDiff_norm_sq ℝ)

lemma bumpPrim_contDiff : ContDiff ℝ ∞ (bumpPrim : E n → ℝ) :=
  Fb_contDiff.comp (contDiff_norm_sq ℝ)

lemma bump_eq_zero {z : E n} (h : 1 < ‖z‖) : bump z = 0 :=
  fb_eq_zero (by nlinarith)

lemma bumpPrim_eq_zero {z : E n} (h : 1 ≤ ‖z‖) : bumpPrim z = 0 :=
  Fb_eq_zero (by nlinarith)

lemma bump_nonneg (z : E n) : 0 ≤ bump z := fb_nonneg _

lemma bump_neg (z : E n) : bump (-z) = bump z := by simp [bump]

lemma bump_hasCompactSupport : HasCompactSupport (bump : E n → ℝ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E n) 1) ?_
  intro z hz
  by_contra h
  exact hz (bump_eq_zero (by simpa using h))

lemma bumpPrim_hasCompactSupport : HasCompactSupport (bumpPrim : E n → ℝ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E n) 1) ?_
  intro z hz
  by_contra h
  exact hz (bumpPrim_eq_zero (by simp at h; exact h.le))

lemma hasFDerivAt_bumpPrim (z : E n) :
    HasFDerivAt (bumpPrim : E n → ℝ) (bump z • innerSL ℝ z) z := by
  have h1 := (hasFDerivAt_id z).norm_sq
  have h2 : HasDerivAt Fb (deriv Fb (‖z‖ ^ 2)) (‖z‖ ^ 2) :=
    (Fb_contDiff.differentiable (by simp) _).hasDerivAt
  have h3 : HasFDerivAt (bumpPrim : E n → ℝ) _ z := h2.comp_hasFDerivAt z h1
  refine h3.congr_fderiv ?_
  ext h
  simp [bump, fb]
  ring

/-- The normalization constant `∫ φ`. -/
noncomputable def bumpMass (n : ℕ) : ℝ := ∫ z : E n, bump z

lemma bumpMass_pos [NeZero n] : 0 < bumpMass n := by
  obtain ⟨s, hs0, hs1, hs⟩ := exists_fb_pos
  obtain ⟨i⟩ : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  set z : E n := Real.sqrt s • EuclideanSpace.single i (1 : ℝ) with hz
  have hnorm : ‖z‖ ^ 2 = s := by
    rw [hz, norm_smul]; simp [Real.sq_sqrt hs0.le]
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := z)
    (bump_contDiff.continuous) bump_hasCompactSupport bump_nonneg ?_
  simp only [bump, hnorm]
  exact hs.ne'

end Bump



/-! ### Further properties of the profile `fb` -/

lemma fb_eq_zero_of_one_le {s : ℝ} (h : 1 ≤ s) : fb s = 0 := by
  have : deriv Fb s = 0 := by
    have hmax : IsLocalMax Fb s := Filter.Eventually.of_forall fun t => by
      rw [Fb_eq_zero h]; simpa [Fb] using Real.smoothTransition.nonneg (1 - t)
    exact hmax.deriv_eq_zero
  simp [fb, this]

lemma fb_eq_zero_of_neg {s : ℝ} (h : s < 0) : fb s = 0 := by
  have : deriv Fb s = 0 := by
    have : Fb =ᶠ[𝓝 s] fun _ => -1 := by
      filter_upwards [Iio_mem_nhds h] with t ht
      have ht' : t < 0 := ht
      simp [Fb, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 1 - t)]
    rw [this.deriv_eq]; simp
  simp [fb, this]

lemma deriv_fb_eq_zero_of_one_le {s : ℝ} (h : 1 ≤ s) : deriv fb s = 0 := by
  have hmin : IsLocalMin fb s := Filter.Eventually.of_forall fun t => by
    rw [fb_eq_zero_of_one_le h]; exact fb_nonneg t
  exact hmin.deriv_eq_zero

lemma deriv_fb_eq_zero_of_neg {s : ℝ} (h : s < 0) : deriv fb s = 0 := by
  have : fb =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds h] with t ht using fb_eq_zero_of_neg ht
  rw [this.deriv_eq]; simp

lemma deriv_fb_contDiff : ContDiff ℝ ∞ (deriv fb) := (contDiff_infty_iff_deriv.1 fb_contDiff).2

/-- Boundedness of `t ↦ t * fb' t`. -/
lemma exists_bound_deriv_fb : ∃ M : ℝ, ∀ t, |t * deriv fb t| ≤ M := by
  have hc : Continuous fun t => t * deriv fb t := continuous_id.mul deriv_fb_contDiff.continuous
  have hs : HasCompactSupport fun t => t * deriv fb t := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1)) ?_
    intro t ht
    by_contra h
    simp only [mem_Icc, not_and_or, not_le] at h
    rcases h with h | h
    · exact ht (by simp [deriv_fb_eq_zero_of_neg h])
    · exact ht (by simp [deriv_fb_eq_zero_of_one_le h.le])
  obtain ⟨M, hM⟩ := hc.norm.bounded_above_of_compact_support hs.norm
  exact ⟨M, fun t => by simpa using hM t⟩

/-- A uniform upper bound for `fb`. -/
lemma exists_bound_fb : ∃ B : ℝ, 0 ≤ B ∧ ∀ s, fb s ≤ B := by
  have hs : HasCompactSupport fb := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1)) ?_
    intro t ht
    by_contra h
    simp only [mem_Icc, not_and_or, not_le] at h
    rcases h with h | h
    · exact ht (fb_eq_zero_of_neg h)
    · exact ht (fb_eq_zero_of_one_le h.le)
  obtain ⟨B, hB⟩ := fb_contDiff.continuous.norm.bounded_above_of_compact_support hs.norm
  refine ⟨B, ?_, fun s => ?_⟩
  · simpa using (norm_nonneg _).trans (hB 0)
  · have := hB s
    simp only [Real.norm_eq_abs, abs_abs] at this
    exact (le_abs_self _).trans this

/-- The sup of `fb`. -/
def fbSup : ℝ := Classical.choose exists_bound_fb

lemma fbSup_nonneg : 0 ≤ fbSup := (Classical.choose_spec exists_bound_fb).1

lemma fb_le (s : ℝ) : fb s ≤ fbSup := (Classical.choose_spec exists_bound_fb).2 s

/-- Convolution `H ⋆ ψ` written as an integral. -/
def conv (H ψ : 𝔼 → ℝ) (x : 𝔼) : ℝ := ∫ y, H y * ψ (x - y)

theorem conv_eq_convolution (H ψ : 𝔼 → ℝ) :
    conv H ψ = H ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ψ := by
  funext x
  simp [conv, convolution_def]

theorem integrable_conv_integrand {H : 𝔼 → ℝ} (hH : LocallyIntegrable H volume) {ψ : 𝔼 → ℝ}
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (x : 𝔼) :
    Integrable (fun y => H y * ψ (x - y)) volume :=
  hH.integrable_smul_right_of_hasCompactSupport (g := fun y => ψ (x - y))
    (hψ.comp (continuous_const.sub continuous_id)) (hc.comp_homeomorph (Homeomorph.subLeft x))

theorem contDiff_conv {H : 𝔼 → ℝ} (hH : LocallyIntegrable H volume) {ψ : 𝔼 → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) : ContDiff ℝ ∞ (conv H ψ) := by
  rw [conv_eq_convolution]
  exact hc.contDiff_convolution_right (n := ⊤) _ hH hψ

theorem fderiv_conv_apply {H : 𝔼 → ℝ} (hH : LocallyIntegrable H volume) {ψ : 𝔼 → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (x v : 𝔼) :
    fderiv ℝ (conv H ψ) x v = ∫ y, H y * fderiv ℝ ψ (x - y) v := by
  have h1 := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hH
    (hψ.of_le (by simp)) x
  rw [← conv_eq_convolution] at h1
  rw [h1.fderiv, convolution_def]
  have hint : Integrable (fun t => (ContinuousLinearMap.precompR 𝔼 (ContinuousLinearMap.mul ℝ ℝ))
      (H t) (fderiv ℝ ψ (x - t))) volume := by
    have := hH.integrable_smul_right_of_hasCompactSupport (g := fun t => fderiv ℝ ψ (x - t))
      ((hψ.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id))
      (hc.fderiv (𝕜 := ℝ) |>.comp_homeomorph (Homeomorph.subLeft x))
    refine this.congr (Eventually.of_forall fun t => ?_)
    ext w
    simp
  rw [ContinuousLinearMap.integral_apply hint]
  simp

theorem contDiff_fderiv_apply {ψ : 𝔼 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (v : 𝔼) :
    ContDiff ℝ ∞ (fun z => fderiv ℝ ψ z v) :=
  (hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem laplacian_conv {H : 𝔼 → ℝ} (hH : LocallyIntegrable H volume) {ψ : 𝔼 → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (x : 𝔼) :
    (Δ (conv H ψ)) x = ∫ y, H y * (Δ ψ) (x - y) := by
  rw [laplacian_eq_sum_fderiv ((contDiff_conv hH hψ hc).of_le (by simp))]
  have h1 : ∀ i : Fin n, (fun y => fderiv ℝ (conv H ψ) y (EuclideanSpace.single i 1)) =
      conv H (fun z => fderiv ℝ ψ z (EuclideanSpace.single i 1)) := by
    intro i
    funext y
    rw [fderiv_conv_apply hH hψ hc]
    rfl
  have h2 : ∀ i : Fin n, fderiv ℝ (fun y => fderiv ℝ (conv H ψ) y (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single i 1) =
      ∫ y, H y * fderiv ℝ (fun z => fderiv ℝ ψ z (EuclideanSpace.single i 1)) (x - y)
        (EuclideanSpace.single i 1) := by
    intro i
    rw [h1 i, fderiv_conv_apply hH (contDiff_fderiv_apply hψ _) (hc.fderiv_apply (𝕜 := ℝ) _)]
  simp_rw [h2]
  rw [← integral_finsetSum]
  · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [laplacian_eq_sum_fderiv (hψ.of_le (by simp)), Finset.mul_sum]
  · intro i _
    exact integrable_conv_integrand hH
      (((contDiff_fderiv_apply hψ _).fderiv_right (m := ∞) (by simp)).clm_apply
        contDiff_const).continuous
      (((hc.fderiv_apply (𝕜 := ℝ) _).fderiv_apply (𝕜 := ℝ) _)) x


end Mollifier
end Rigidity
