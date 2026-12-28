-- Modified for the FCC project. Lean 4.37 compatibility and proof or lint changes.
/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.Basic
import Rigidity.Cube
import Rigidity.Mollifier

/-!
# Interior estimates for harmonic functions

Main result (`Rigidity.Harmonic.norm_fderiv_fderiv_le_of_harmonic_cube`): there is a constant `C n`
such that if `w` is harmonic near the closed cube `x₀ + [-r,r]ⁿ` and `a` is affine, then for
`y ∈ x₀ + (-r/2, r/2)ⁿ`
`‖D²w(y)‖ ≤ C r⁻² ⨍_{x₀ + (-r,r)ⁿ} |w - a|`.

Mathlib has no mean value property for harmonic functions in `ℝⁿ`, so we prove it.  The route
avoids spheres and the divergence theorem on balls: for a radial bump `φ(z) = f(‖z‖²)` with
`f = 2 F'`, `Φ(z) = F(‖z‖²)` satisfies `DΦ(z) = φ(z) ⟪z, ·⟫`, so that
`d/dρ ∫ w(y + ρ z) φ(z) dz = ∫ Dw(y+ρ z)(z) φ(z) dz = ∫ ⟪∇w(y+ρz), ∇Φ(z)⟫ dz
 = -ρ ∫ Δw(y+ρz) Φ(z) dz = 0`
(integration by parts in `ℝⁿ`, `Φ` compactly supported).  Hence `∫ w(y+ρz)φ(z)dz = w(y) ∫ φ`.
Writing this as a convolution with a smooth compactly supported kernel gives the derivative
bounds by differentiating the kernel.

The code was written by Claude Opus 5.5 and Claude Sonnet 5.5 (Anthropic), under the guidance
of the author.
-/

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff InnerProductSpace

namespace Rigidity
namespace Harmonic

open Rigidity.Mollifier

section MVP

variable {n : ℕ}

/-- Differentiation of the spherical-type mean under the integral sign. -/
lemma hasDerivAt_mean {g : E n → ℝ} (hg : ContDiff ℝ 1 g) (y : E n) (ρ₀ : ℝ) :
    HasDerivAt (fun ρ : ℝ => ∫ z : E n, g (y + ρ • z) * bump z)
      (∫ z : E n, fderiv ℝ g (y + ρ₀ • z) z * bump z) ρ₀ := by
  have hgc : Continuous g := hg.continuous
  have hdg : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
  have hbc : Continuous (bump : E n → ℝ) := bump_contDiff.continuous
  -- the derivative integrand is continuous in `(ρ, z)`
  have hcont : Continuous (fun p : ℝ × E n => fderiv ℝ g (y + p.1 • p.2) p.2 * bump p.2) := by
    have : Continuous (fun p : ℝ × E n => y + p.1 • p.2) := by fun_prop
    exact ((hdg.comp this).clm_apply continuous_snd).mul (hbc.comp continuous_snd)
  obtain ⟨C, hC⟩ := (isCompact_closedBall ρ₀ 1 |>.prod (isCompact_closedBall (0 : E n) 1)
    ).exists_bound_of_continuousOn hcont.continuousOn
  let bd : E n → ℝ := (closedBall (0 : E n) 1).indicator (fun _ => C)
  have hbd : Integrable bd := by
    refine (integrable_indicator_iff measurableSet_closedBall).2 ?_
    exact integrableOn_const (measure_closedBall_lt_top.ne)
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun ρ z => g (y + ρ • z) * bump z)
    (F' := fun ρ z => fderiv ℝ g (y + ρ • z) z * bump z) (x₀ := ρ₀) (s := ball ρ₀ 1)
    (ball_mem_nhds _ one_pos) ?_ ?_ ?_ ?_ hbd ?_
  · exact this.2
  · refine Eventually.of_forall fun ρ => Continuous.aestronglyMeasurable ?_
    have : Continuous (fun z : E n => y + ρ • z) := by fun_prop
    exact (hgc.comp this).mul hbc
  · refine Continuous.integrable_of_hasCompactSupport ?_ bump_hasCompactSupport.mul_left
    have : Continuous (fun z : E n => y + ρ₀ • z) := by fun_prop
    exact (hgc.comp this).mul hbc
  · exact (hcont.comp (Continuous.prodMk_right ρ₀)).aestronglyMeasurable
  · refine Eventually.of_forall fun z ρ hρ => ?_
    by_cases hz : z ∈ closedBall (0 : E n) 1
    · have := hC (ρ, z) ⟨ball_subset_closedBall hρ, hz⟩
      simpa [bd, hz] using this
    · have h1 : 1 < ‖z‖ := by simpa using hz
      simp [bd, hz, bump_eq_zero h1]
  · refine Eventually.of_forall fun z ρ _ => ?_
    have h1 : HasDerivAt (fun ρ : ℝ => y + ρ • z) z ρ := by
      simpa using ((hasDerivAt_id ρ).smul_const z).const_add y
    have h2 : HasFDerivAt g (fderiv ℝ g (y + ρ • z)) (y + ρ • z) :=
      (hg.differentiable (by simp) _).hasFDerivAt
    exact (h2.comp_hasDerivAt ρ h1).mul_const (bump z)


/-- Integration by parts: `∫ Dg(y+ρz)(z) φ(z) dz = -ρ ∫ Δg(y+ρz) Φ(z) dz`. -/
lemma integral_fderiv_mul_bump {g : E n → ℝ} (hg : ContDiff ℝ 2 g) (y : E n) (ρ : ℝ) :
    ∫ z : E n, fderiv ℝ g (y + ρ • z) z * bump z =
      -ρ * ∫ z : E n, Laplacian.laplacian g (y + ρ • z) * bumpPrim z := by
  have hg1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hg2 : Continuous (fderiv ℝ (fderiv ℝ g)) := hg1.continuous_fderiv (by simp)
  have hbc : Continuous (bump : E n → ℝ) := bump_contDiff.continuous
  have hPc : Continuous (bumpPrim : E n → ℝ) := bumpPrim_contDiff.continuous
  have hlin : Continuous (fun z : E n => y + ρ • z) := by fun_prop
  set b := eb n with hb
  have hfd : ∀ z : E n, fderiv ℝ bumpPrim z = bump z • innerSL ℝ z := fun z =>
    (hasFDerivAt_bumpPrim z).fderiv
  have hfd' : ∀ (i : Fin n) (z : E n), fderiv ℝ bumpPrim z (b i) = bump z * ⟪z, b i⟫_ℝ := by
    intro i z; simp [hfd]
  have hexp : ∀ (L : E n →L[ℝ] ℝ) (z : E n), L z = ∑ i, ⟪b i, z⟫_ℝ * L (b i) := by
    intro L z
    conv_lhs => rw [← b.sum_repr' z]
    simp
  have hsplit : ∀ z : E n, fderiv ℝ g (y + ρ • z) z * bump z =
      ∑ i, fderiv ℝ g (y + ρ • z) (b i) * fderiv ℝ bumpPrim z (b i) := by
    intro z
    rw [hexp (fderiv ℝ g (y + ρ • z)) z, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hfd', real_inner_comm]
    ring
  -- derivative of `f_i(z) = ∂ᵢg(y+ρz)`
  have hfi : ∀ (i : Fin n) (z : E n), HasFDerivAt (fun z : E n => fderiv ℝ g (y + ρ • z) (b i))
      ((ContinuousLinearMap.apply ℝ ℝ (b i)).comp
        ((fderiv ℝ (fderiv ℝ g) (y + ρ • z)).comp (ρ • ContinuousLinearMap.id ℝ (E n)))) z := by
    intro i z
    have hA : HasFDerivAt (fun x => fderiv ℝ g x (b i))
        ((ContinuousLinearMap.apply ℝ ℝ (b i)).comp (fderiv ℝ (fderiv ℝ g) (y + ρ • z)))
        (y + ρ • z) :=
      (ContinuousLinearMap.apply ℝ ℝ (b i)).hasFDerivAt.comp _
        ((hg1.differentiable (by simp) _).hasFDerivAt)
    have hB : HasFDerivAt (fun z : E n => y + ρ • z) (ρ • ContinuousLinearMap.id ℝ (E n)) z :=
      ((hasFDerivAt_id z).const_smul ρ).const_add y
    exact hA.comp z hB
  have hfi' : ∀ (i : Fin n) (z : E n),
      fderiv ℝ (fun z : E n => fderiv ℝ g (y + ρ • z) (b i)) z (b i) =
        ρ * fderiv ℝ (fderiv ℝ g) (y + ρ • z) (b i) (b i) := by
    intro i z
    rw [(hfi i z).fderiv]
    simp
  have hc1 : ∀ i : Fin n, Continuous (fun z : E n => fderiv ℝ g (y + ρ • z) (b i)) := fun i =>
    ((hg1.continuous).comp hlin).clm_apply continuous_const
  have hc2 : ∀ i : Fin n, Continuous (fun z : E n =>
      fderiv ℝ (fderiv ℝ g) (y + ρ • z) (b i) (b i)) := fun i =>
    (((hg2.comp hlin).clm_apply continuous_const).clm_apply continuous_const)
  have hint1 : ∀ i : Fin n, Integrable (fun z : E n =>
      fderiv ℝ g (y + ρ • z) (b i) * fderiv ℝ bumpPrim z (b i)) := by
    intro i
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · simp only [hfd']
      exact (hc1 i).mul (hbc.mul (continuous_id.inner continuous_const))
    · simp only [hfd']
      exact (bump_hasCompactSupport.mul_right).mul_left
  have key : ∀ i : Fin n, ∫ z : E n, fderiv ℝ g (y + ρ • z) (b i) * fderiv ℝ bumpPrim z (b i) =
      -∫ z : E n, (ρ * fderiv ℝ (fderiv ℝ g) (y + ρ • z) (b i) (b i)) * bumpPrim z := by
    intro i
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun z : E n => fderiv ℝ g (y + ρ • z) (b i)) (g := bumpPrim) (v := b i)
      ?_ (hint1 i) ?_ (fun x _ => (hfi i x).differentiableAt) (fun x _ => ?_)
    · simp only [hfi'] at h
      exact h
    · simp only [hfi']
      refine Continuous.integrable_of_hasCompactSupport ?_ bumpPrim_hasCompactSupport.mul_left
      exact (continuous_const.mul (hc2 i)).mul hPc
    · exact Continuous.integrable_of_hasCompactSupport ((hc1 i).mul hPc)
        bumpPrim_hasCompactSupport.mul_left
    · exact bumpPrim_contDiff.differentiable (by simp) x
  simp_rw [hsplit]
  rw [integral_finsetSum _ (fun i _ => hint1 i)]
  simp_rw [key]
  rw [Finset.sum_neg_distrib, neg_mul, ← integral_const_mul]
  congr 1
  rw [← integral_finsetSum]
  · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [laplacian_eq_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · intro i _
    refine Continuous.integrable_of_hasCompactSupport ?_ bumpPrim_hasCompactSupport.mul_left
    exact (continuous_const.mul (hc2 i)).mul hPc


/-- **Mean value property** (for the radial weight `φ`): if `g` is `C²` and harmonic on the closed
ball `B̄(y, R)`, then `∫ g(y + R z) φ(z) dz = g(y) ∫ φ`. -/
theorem mean_value_bump {g : E n → ℝ} (hg : ContDiff ℝ 2 g) (y : E n) {R : ℝ} (hR : 0 ≤ R)
    (hΔ : ∀ x ∈ closedBall y R, Laplacian.laplacian g x = 0) :
    ∫ z : E n, g (y + R • z) * bump z = g y * bumpMass n := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  set M : ℝ → ℝ := fun ρ => ∫ z : E n, g (y + ρ • z) * bump z with hM
  have hd : ∀ ρ, HasDerivAt M (∫ z : E n, fderiv ℝ g (y + ρ • z) z * bump z) ρ :=
    fun ρ => hasDerivAt_mean hg1 y ρ
  have hM0 : M 0 = g y * bumpMass n := by
    simp only [hM, zero_smul, add_zero, bumpMass]
    rw [integral_const_mul]
  have hzero : ∀ ρ ∈ Icc 0 R, ∫ z : E n, fderiv ℝ g (y + ρ • z) z * bump z = 0 := by
    intro ρ hρ
    rw [integral_fderiv_mul_bump hg y ρ]
    have : ∫ z : E n, Laplacian.laplacian g (y + ρ • z) * bumpPrim z = 0 := by
      refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : 1 ≤ ‖z‖
      · simp [bumpPrim_eq_zero hz]
      · have hz' : ‖z‖ < 1 := not_le.1 hz
        have : y + ρ • z ∈ closedBall y R := by
          rw [mem_closedBall, dist_eq_norm]
          simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ.1]
          nlinarith [hρ.2, hρ.1]
        simp [hΔ _ this]
    rw [this, mul_zero]
  rcases hR.eq_or_lt with rfl | hRpos
  · simp [zero_smul, add_zero, bumpMass, integral_const_mul]
  · obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope M hRpos
      (fun ρ _ => (hd ρ).continuousAt.continuousWithinAt)
      (fun ρ _ => (hd ρ).differentiableAt.differentiableWithinAt)
    rw [(hd c).deriv, hzero c ⟨hc.1.le, hc.2.le⟩] at hcd
    have : M R = M 0 := by
      have h := hcd
      field_simp at h
      linarith
    rw [← hM0, ← this]

end MVP


section Conv

variable {n : ℕ}

/-- The rescaled kernel `ψ_R(t) = φ(R⁻¹ t)`. -/
noncomputable def kern (R : ℝ) (t : E n) : ℝ := bump (R⁻¹ • t)

lemma kern_contDiff (R : ℝ) : ContDiff ℝ ∞ (kern R : E n → ℝ) :=
  bump_contDiff.comp (contDiff_id.const_smul R⁻¹)

lemma kern_hasCompactSupport {R : ℝ} (hR : 0 < R) : HasCompactSupport (kern R : E n → ℝ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E n) R) ?_
  intro t ht
  by_contra h
  apply ht
  apply bump_eq_zero
  have h' : R < ‖t‖ := by simpa using h
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hR]
  rw [inv_mul_eq_div, lt_div_iff₀ hR]; linarith

lemma norm_fderiv_fderiv_kern_le {R : ℝ} (hR : 0 < R) {M : ℝ}
    (hM : ∀ z : E n, ‖iteratedFDeriv ℝ 2 (bump : E n → ℝ) z‖ ≤ M) (t : E n) :
    ‖fderiv ℝ (fderiv ℝ (kern R : E n → ℝ)) t‖ ≤ M * (R⁻¹) ^ 2 := by
  have h1 : ‖fderiv ℝ (fderiv ℝ (kern R : E n → ℝ)) t‖ =
      ‖iteratedFDeriv ℝ 2 (kern R : E n → ℝ) t‖ := by
    rw [← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 1), norm_iteratedFDeriv_one]
  rw [h1]
  let S : E n →L[ℝ] E n := R⁻¹ • ContinuousLinearMap.id ℝ (E n)
  have hS : (kern R : E n → ℝ) = (bump : E n → ℝ) ∘ S := by
    ext t; simp [kern, S]
  rw [hS, S.iteratedFDeriv_comp_right bump_contDiff (x := t) (i := 2) (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hSn : ‖S‖ ≤ R⁻¹ := by
    refine (norm_smul_le R⁻¹ (ContinuousLinearMap.id ℝ (E n))).trans ?_
    simp only [norm_inv, Real.norm_eq_abs, abs_of_pos hR]
    calc R⁻¹ * ‖ContinuousLinearMap.id ℝ (E n)‖ ≤ R⁻¹ * 1 :=
          by gcongr; exact ContinuousLinearMap.norm_id_le
      _ = R⁻¹ := mul_one _
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc _ ≤ M * ‖S‖ ^ 2 := by gcongr; exact hM _
    _ ≤ M * (R⁻¹) ^ 2 := by
      gcongr
      exact (norm_nonneg _).trans (hM 0) |> fun h => h
      

/-- Smooth convolution `y ↦ ∫ f(x) ψ_R(y - x) dx`. -/
noncomputable def smoothed (R : ℝ) (f : E n → ℝ) (y : E n) : ℝ :=
  ∫ x : E n, f x * kern R (y - x)

lemma smoothed_eq_convolution (R : ℝ) (f : E n → ℝ) :
    smoothed R f = convolution f (kern R) (ContinuousLinearMap.mul ℝ ℝ) volume := by
  exact conv_eq_convolution f (kern R)

lemma norm_fderiv_fderiv_smoothed_le {f : E n → ℝ} (hf : Integrable f) {R : ℝ} (hR : 0 < R)
    {M : ℝ} (hM : ∀ z : E n, ‖iteratedFDeriv ℝ 2 (bump : E n → ℝ) z‖ ≤ M) (y : E n) :
    ‖fderiv ℝ (fderiv ℝ (smoothed R f)) y‖ ≤ M * (R⁻¹) ^ 2 * ∫ x, ‖f x‖ := by
  set L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ with hL
  have hc := kern_hasCompactSupport (n := n) hR
  have hψ := kern_contDiff (n := n) R
  have h1 : ∀ y', HasFDerivAt (smoothed R f)
      ((convolution f (fderiv ℝ (kern R)) (L.precompR (E n)) volume) y') y' := by
    intro y'
    rw [smoothed_eq_convolution]
    exact hc.hasFDerivAt_convolution_right L hf.locallyIntegrable (hψ.of_le (by simp)) y'
  have h1' : fderiv ℝ (smoothed R f) =
      convolution f (fderiv ℝ (kern R)) (L.precompR (E n)) volume :=
    funext fun y' => (h1 y').fderiv
  have hc' : HasCompactSupport (fderiv ℝ (kern R : E n → ℝ)) := hc.fderiv (𝕜 := ℝ)
  have hψ' : ContDiff ℝ 1 (fderiv ℝ (kern R : E n → ℝ)) :=
    hψ.fderiv_right (m := 1) (by simp)
  have h2 := hc'.hasFDerivAt_convolution_right (L.precompR (E n)) hf.locallyIntegrable hψ' y
  rw [h1']
  rw [h2.fderiv]
  simp only [convolution_def]
  refine (norm_integral_le_of_norm_le (g := fun x => ‖f x‖ * (M * (R⁻¹) ^ 2)) ?_
    (Eventually.of_forall fun x => ?_)).trans ?_
  · exact (hf.norm.mul_const (M * (R⁻¹) ^ 2))
  · let A : E n →L[ℝ] E n →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ (kern R)) (y - x)
    have hmul : ((L.precompR (E n)).precompR (E n)) (f x) A = f x • A := by
      rw [hL]
      ext u v
      rfl
    change ‖((L.precompR (E n)).precompR (E n)) (f x) A‖ ≤ _
    have hscalar {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        (B : E n →L[ℝ] F) (r : ℝ) : ‖r • B‖ = ‖r‖ * ‖B‖ := norm_smul r B
    rw [hmul, hscalar (F := E n →L[ℝ] ℝ) A (f x)]
    exact mul_le_mul_of_nonneg_left (norm_fderiv_fderiv_kern_le hR hM (y - x)) (norm_nonneg _)
  · rw [integral_mul_const]; exact le_of_eq (by ring)


lemma exists_bumpBound (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : E n, ‖iteratedFDeriv ℝ 2 (bump : E n → ℝ) z‖ ≤ M := by
  obtain ⟨M, hM⟩ :=
    (bump_contDiff.continuous_iteratedFDeriv (m := 2) (by simp)).bounded_above_of_compact_support
      (bump_hasCompactSupport.iteratedFDeriv 2)
  exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩

/-- A bound for `‖D²φ‖`. -/
noncomputable def bumpBound (n : ℕ) : ℝ := Classical.choose (exists_bumpBound n)

lemma bumpBound_nonneg (n : ℕ) : 0 ≤ bumpBound n :=
  (Classical.choose_spec (exists_bumpBound n)).1

lemma norm_iteratedFDeriv_bump_le (z : E n) :
    ‖iteratedFDeriv ℝ 2 (bump : E n → ℝ) z‖ ≤ bumpBound n :=
  (Classical.choose_spec (exists_bumpBound n)).2 z

lemma exists_bumpBound1 (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : E n, ‖iteratedFDeriv ℝ 1 (bump : E n → ℝ) z‖ ≤ M := by
  obtain ⟨M, hM⟩ :=
    (bump_contDiff.continuous_iteratedFDeriv (m := 1) (by simp)).bounded_above_of_compact_support
      (bump_hasCompactSupport.iteratedFDeriv 1)
  exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩

/-- A bound for `‖Dφ‖`. -/
noncomputable def bumpBound1 (n : ℕ) : ℝ := Classical.choose (exists_bumpBound1 n)

lemma bumpBound1_nonneg (n : ℕ) : 0 ≤ bumpBound1 n :=
  (Classical.choose_spec (exists_bumpBound1 n)).1

lemma norm_iteratedFDeriv_one_bump_le (z : E n) :
    ‖iteratedFDeriv ℝ 1 (bump : E n → ℝ) z‖ ≤ bumpBound1 n :=
  (Classical.choose_spec (exists_bumpBound1 n)).2 z

lemma norm_fderiv_kern_le {R : ℝ} (hR : 0 < R) {M : ℝ}
    (hM : ∀ z : E n, ‖iteratedFDeriv ℝ 1 (bump : E n → ℝ) z‖ ≤ M) (t : E n) :
    ‖fderiv ℝ (kern R : E n → ℝ) t‖ ≤ M * R⁻¹ := by
  rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
  let S : E n →L[ℝ] E n := R⁻¹ • ContinuousLinearMap.id ℝ (E n)
  have hS : (kern R : E n → ℝ) = (bump : E n → ℝ) ∘ S := by
    ext t; simp [kern, S]
  rw [hS, S.iteratedFDeriv_comp_right bump_contDiff (x := t) (i := 1) (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hSn : ‖S‖ ≤ R⁻¹ := by
    refine (norm_smul_le R⁻¹ (ContinuousLinearMap.id ℝ (E n))).trans ?_
    simp only [norm_inv, Real.norm_eq_abs, abs_of_pos hR]
    calc R⁻¹ * ‖ContinuousLinearMap.id ℝ (E n)‖ ≤ R⁻¹ * 1 :=
          by gcongr; exact ContinuousLinearMap.norm_id_le
      _ = R⁻¹ := mul_one _
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]
  calc _ ≤ M * ‖S‖ := by gcongr; exact hM _
    _ ≤ M * R⁻¹ := by gcongr; exact (norm_nonneg _).trans (hM 0)

lemma norm_fderiv_smoothed_le {f : E n → ℝ} (hf : Integrable f) {R : ℝ} (hR : 0 < R)
    {M : ℝ} (hM : ∀ z : E n, ‖iteratedFDeriv ℝ 1 (bump : E n → ℝ) z‖ ≤ M) (y : E n) :
    ‖fderiv ℝ (smoothed R f) y‖ ≤ M * R⁻¹ * ∫ x, ‖f x‖ := by
  set L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ with hL
  have hc := kern_hasCompactSupport (n := n) hR
  have hψ := kern_contDiff (n := n) R
  have h1 : HasFDerivAt (smoothed R f)
      ((convolution f (fderiv ℝ (kern R)) (L.precompR (E n)) volume) y) y := by
    rw [smoothed_eq_convolution]
    exact hc.hasFDerivAt_convolution_right L hf.locallyIntegrable (hψ.of_le (by simp)) y
  rw [h1.fderiv, convolution_def]
  have hL1 : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
  have hL2 := (ContinuousLinearMap.norm_precompR_le (E n) L).trans hL1
  refine (norm_integral_le_of_norm_le (g := fun x => ‖f x‖ * (M * R⁻¹)) ?_
    (Eventually.of_forall fun x => ?_)).trans ?_
  · exact hf.norm.mul_const _
  · have h3 := ContinuousLinearMap.le_opNorm₂ (L.precompR (E n)) (f x)
      (fderiv ℝ (kern R) (y - x))
    have := norm_fderiv_kern_le hR hM (y - x)
    refine h3.trans ?_
    calc _ ≤ 1 * ‖f x‖ * (M * R⁻¹) := by gcongr
      _ = _ := by ring
  · rw [integral_mul_const]; exact le_of_eq (by ring)

/-- Mean value property in convolution form. -/
lemma smoothed_eq_of_harmonic {g : E n → ℝ} (hg : ContDiff ℝ 2 g) (y : E n) {R : ℝ}
    (hR : 0 < R) (hΔ : ∀ x ∈ closedBall y R, Laplacian.laplacian g x = 0) :
    smoothed R g y = R ^ n * bumpMass n * g y := by
  have h1 := mean_value_bump hg y hR.le hΔ
  unfold smoothed
  -- substitute `x = y - t`
  have e1 : ∫ x : E n, g x * kern R (y - x) = ∫ t : E n, g (y - t) * kern R t := by
    rw [← integral_sub_left_eq_self (fun x : E n => g x * kern R (y - x)) volume y]
    simp
  have e2 : ∫ t : E n, g (y - t) * kern R t = ∫ s : E n, g (y + s) * kern R s := by
    rw [← integral_neg_eq_self (fun t : E n => g (y - t) * kern R t) volume]
    simp [kern, bump_neg, sub_eq_add_neg]
  have e3 := Measure.integral_comp_smul volume (fun s : E n => g (y + s) * kern R s) R
  simp only [finrank_euclideanSpace_fin] at e3
  have e4 : ∫ u : E n, g (y + R • u) * kern R (R • u) = ∫ u : E n, g (y + R • u) * bump u := by
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp [kern, smul_smul, inv_mul_cancel₀ hR.ne']
  rw [e4, h1] at e3
  rw [e1, e2]
  have hRn : (0 : ℝ) < R ^ n := pow_pos hR n
  rw [abs_of_pos (inv_pos.2 hRn), smul_eq_mul] at e3
  field_simp at e3 ⊢
  linarith

end Conv

section Cube

variable {n : ℕ}

/-- one-dimensional cutoff -/
noncomputable def cut1 (r₁ r₂ t : ℝ) : ℝ :=
  Real.smoothTransition ((r₂ ^ 2 - t ^ 2) / (r₂ ^ 2 - r₁ ^ 2))

/-- cutoff, equal to `1` on `x₀ + [-r₁, r₁]ⁿ` and `0` outside `x₀ + (-r₂, r₂)ⁿ`. -/
noncomputable def cutoff (x₀ : E n) (r₁ r₂ : ℝ) (x : E n) : ℝ := ∏ i, cut1 r₁ r₂ (x i - x₀ i)

lemma cutoff_contDiff (x₀ : E n) (r₁ r₂ : ℝ) : ContDiff ℝ ∞ (cutoff x₀ r₁ r₂) := by
  unfold cutoff cut1
  refine contDiff_prod fun i _ => ?_
  refine Real.smoothTransition.contDiff.comp ?_
  have : ContDiff ℝ ∞ (fun x : E n => x i - x₀ i) :=
    ((EuclideanSpace.proj i : E n →L[ℝ] ℝ).contDiff).sub contDiff_const
  fun_prop

lemma cutoff_nonneg (x₀ : E n) (r₁ r₂ : ℝ) (x : E n) : 0 ≤ cutoff x₀ r₁ r₂ x :=
  Finset.prod_nonneg fun _ _ => Real.smoothTransition.nonneg _

lemma cutoff_le_one (x₀ : E n) (r₁ r₂ : ℝ) (x : E n) : cutoff x₀ r₁ r₂ x ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => Real.smoothTransition.nonneg _)
    fun _ _ => Real.smoothTransition.le_one _

lemma cutoff_eq_one {x₀ x : E n} {r₁ r₂ : ℝ} (h12 : r₁ < r₂) (hr₁ : 0 ≤ r₁)
    (hx : ∀ i, |x i - x₀ i| ≤ r₁) : cutoff x₀ r₁ r₂ x = 1 := by
  unfold cutoff cut1
  refine Finset.prod_eq_one fun i _ => ?_
  apply Real.smoothTransition.one_of_one_le
  have hpos : 0 < r₂ ^ 2 - r₁ ^ 2 := by nlinarith
  rw [le_div_iff₀ hpos]
  have : (x i - x₀ i) ^ 2 ≤ r₁ ^ 2 := by
    have := hx i
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  linarith

lemma cutoff_eq_zero_of {x₀ x : E n} {r₁ r₂ : ℝ} (h12 : r₁ < r₂) (hr₁ : 0 ≤ r₁)
    {i : Fin n} (hi : r₂ ≤ |x i - x₀ i|) : cutoff x₀ r₁ r₂ x = 0 := by
  unfold cutoff cut1
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  apply Real.smoothTransition.zero_of_nonpos
  have hpos : 0 < r₂ ^ 2 - r₁ ^ 2 := by nlinarith
  apply div_nonpos_of_nonpos_of_nonneg _ hpos.le
  have : r₂ ^ 2 ≤ (x i - x₀ i) ^ 2 := by
    rw [← sq_abs (x i - x₀ i)]
    exact pow_le_pow_left₀ (by linarith) hi 2
  linarith

end Cube

section Main

variable {n : ℕ}

/-- **Representation by mollification.** A harmonic function on the open cube `x₀ + (-r,r)ⁿ`
agrees on `x₀ + (-r/2,r/2)ⁿ` with `smoothed (r/4) ft` for an integrable `ft` (a cut-off of `w`,
divided by the mass of the kernel) with `∫ |ft| ≤ ((r/4)ⁿ Z)⁻¹ ∫_{cube} |w|`. -/
theorem exists_smoothed_rep [NeZero n] {w : E n → ℝ} {x₀ : E n} {r : ℝ} (hr : 0 < r)
    (hw : InnerProductSpace.HarmonicOnNhd w (cube x₀ r))
    (hint : IntegrableOn w (cube x₀ r)) :
    ∃ ft : E n → ℝ, Integrable ft ∧
      ∫ x, ‖ft x‖ ≤ ((r / 4) ^ n * bumpMass n)⁻¹ * ∫ x in cube x₀ r, ‖w x‖ ∧
      ∀ y' ∈ cube x₀ (r / 2), w y' = smoothed (r / 4) ft y' := by
  set R : ℝ := r / 4 with hRdef
  have hR : 0 < R := by positivity
  set r₁ : ℝ := 3 * r / 4 with hr₁
  set r₂ : ℝ := 7 * r / 8 with hr₂
  have h12 : r₁ < r₂ := by rw [hr₁, hr₂]; linarith only [hr]
  have hr₁0 : 0 ≤ r₁ := by rw [hr₁]; positivity
  set χ : E n → ℝ := cutoff x₀ r₁ r₂ with hχ
  set wt : E n → ℝ := fun x => χ x * w x with hwt
  have hZ := bumpMass_pos (n := n)
  -- smoothness of the cut-off function
  have hwt_smooth : ContDiff ℝ 2 wt := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ cube x₀ r
    · exact ((cutoff_contDiff x₀ r₁ r₂).contDiffAt.of_le (by simp)).mul (hw x hx).1
    · have : ∃ i, r ≤ |x i - x₀ i| := by
        simpa [cube, not_lt] using hx
      obtain ⟨i, hi⟩ := this
      have hev : ∀ᶠ x' in 𝓝 x, r₂ < |x' i - x₀ i| := by
        refine (isOpen_lt continuous_const (by fun_prop)).mem_nhds ?_
        change r₂ < |x i - x₀ i|
        rw [hr₂]; linarith only [hr, hi]
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hev] with x' hx'
      simp [hwt, hχ, cutoff_eq_zero_of h12 hr₁0 hx'.le]
  have hcube₁ : ∀ x ∈ cube x₀ r₁, wt x = w x := by
    intro x hx
    simp [hwt, hχ, cutoff_eq_one h12 hr₁0 (fun i => (hx i).le)]
  have hcube₁sub : cube x₀ r₁ ⊆ cube x₀ r := fun x hx i =>
    (hx i).trans (by rw [hr₁]; linarith only [hr])
  have hΔ : ∀ x ∈ cube x₀ r₁, Laplacian.laplacian wt x = 0 := by
    intro x hx
    have h : wt =ᶠ[𝓝 x] w := by
      filter_upwards [(isOpen_cube x₀ r₁).mem_nhds hx] with x' hx' using hcube₁ x' hx'
    rw [(InnerProductSpace.laplacian_congr_nhds h).eq_of_nhds]
    exact (hw x (hcube₁sub hx)).2.eq_of_nhds
  have hball : ∀ y' ∈ cube x₀ (r / 2), closedBall y' R ⊆ cube x₀ r₁ := by
    intro y' hy' z hz
    have := mem_cube_of_dist hy' (s := R) (by simpa [dist_comm] using hz)
    convert this using 2
    rw [hr₁, hRdef]; ring
  set c₀ : ℝ := (R ^ n * bumpMass n)⁻¹ with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  set ft : E n → ℝ := fun x => c₀ * wt x with hft
  -- integrability
  have hI : Integrable ((cube x₀ r).indicator w) :=
    (integrable_indicator_iff (isOpen_cube x₀ r).measurableSet).2 hint
  have hwt_bound : ∀ x, ‖wt x‖ ≤ ‖(cube x₀ r).indicator w x‖ := by
    intro x
    by_cases hx : x ∈ cube x₀ r
    · rw [Set.indicator_of_mem hx]
      change ‖χ x * w x‖ ≤ ‖w x‖
      rw [norm_mul, Real.norm_of_nonneg (cutoff_nonneg x₀ r₁ r₂ x)]
      calc _ ≤ 1 * ‖w x‖ := by
            gcongr; exact cutoff_le_one x₀ r₁ r₂ x
        _ = ‖w x‖ := one_mul _
    · have : ∃ i, r ≤ |x i - x₀ i| := by
        simpa [cube, not_lt] using hx
      obtain ⟨i, hi⟩ := this
      have hi' : r₂ ≤ |x i - x₀ i| := by rw [hr₂]; linarith only [hr, hi]
      simp [hwt, hχ, cutoff_eq_zero_of h12 hr₁0 hi']
  have hwt_int : Integrable wt :=
    hI.norm.mono' hwt_smooth.continuous.aestronglyMeasurable (Eventually.of_forall hwt_bound)
  have hft_int : Integrable ft := hwt_int.const_mul c₀
  have hint_le : ∫ x, ‖ft x‖ ≤ c₀ * ∫ x in cube x₀ r, ‖w x‖ := by
    have e : ∫ x, ‖ft x‖ = c₀ * ∫ x, ‖wt x‖ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp [hft, norm_mul, abs_of_nonneg hc₀0]
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ hc₀0
    calc ∫ x, ‖wt x‖ ≤ ∫ x, ‖(cube x₀ r).indicator w x‖ :=
          integral_mono hwt_int.norm hI.norm hwt_bound
      _ = ∫ x in cube x₀ r, ‖w x‖ := by
          rw [← integral_indicator (isOpen_cube x₀ r).measurableSet]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          by_cases hx : x ∈ cube x₀ r <;> simp [hx]
  -- representation `w = smoothed R ft` near `y`
  have hrep : ∀ y' ∈ cube x₀ (r / 2), w y' = smoothed R ft y' := by
    intro y' hy'
    have h1 := smoothed_eq_of_harmonic hwt_smooth y' hR
      (fun x hx => hΔ x (hball y' hy' hx))
    have h2 : smoothed R ft y' = c₀ * smoothed R wt y' := by
      unfold smoothed
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hft]; ring
    rw [h2, h1, hcube₁ y' (hball y' hy' (mem_closedBall_self hR.le))]
    rw [hc₀]
    field_simp
  exact ⟨ft, hft_int, hint_le, hrep⟩


/-- **Core interior estimate** (open-cube version, `L¹` norm of `w`).  If `w` is harmonic in the
open cube `x₀ + (-r,r)ⁿ` and integrable there, then for `y ∈ x₀ + (-r/2, r/2)ⁿ`,
`‖D²w(y)‖ ≤ (M/Z) (4/r)^(n+2) ∫_{cube} |w|`. -/
theorem norm_fderiv_fderiv_le_core [NeZero n] {w : E n → ℝ} {x₀ : E n} {r : ℝ} (hr : 0 < r)
    (hw : InnerProductSpace.HarmonicOnNhd w (cube x₀ r))
    (hint : IntegrableOn w (cube x₀ r)) {y : E n} (hy : y ∈ cube x₀ (r / 2)) :
    ‖fderiv ℝ (fderiv ℝ w) y‖ ≤
      bumpBound n / bumpMass n * ((r / 4)⁻¹) ^ (n + 2) * ∫ x in cube x₀ r, ‖w x‖ := by
  obtain ⟨ft, hft_int, hint_le, hrep⟩ := exists_smoothed_rep hr hw hint
  set R : ℝ := r / 4 with hRdef
  have hR : 0 < R := by positivity
  have hZ := bumpMass_pos (n := n)
  set c₀ : ℝ := (R ^ n * bumpMass n)⁻¹ with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  have hEq : w =ᶠ[𝓝 y] smoothed R ft :=
    Filter.eventually_of_mem ((isOpen_cube x₀ _).mem_nhds hy) hrep
  have hEq2 : fderiv ℝ (fderiv ℝ w) y = fderiv ℝ (fderiv ℝ (smoothed R ft)) y :=
    (hEq.fderiv (𝕜 := ℝ)).fderiv_eq
  rw [hEq2]
  refine (norm_fderiv_fderiv_smoothed_le hft_int hR (fun z => norm_iteratedFDeriv_bump_le z)
    y).trans ?_
  calc bumpBound n * (R⁻¹) ^ 2 * ∫ x, ‖ft x‖
      ≤ bumpBound n * (R⁻¹) ^ 2 * (c₀ * ∫ x in cube x₀ r, ‖w x‖) := by
        refine mul_le_mul_of_nonneg_left hint_le ?_
        have := bumpBound_nonneg n
        positivity
    _ = bumpBound n / bumpMass n * (R⁻¹) ^ (n + 2) * ∫ x in cube x₀ r, ‖w x‖ := by
        rw [hc₀, mul_inv, ← inv_pow, pow_add]; ring


/-- **Interior gradient estimate** (open-cube version, `L¹` norm of `w`).  If `w` is harmonic in
the open cube `x₀ + (-r,r)ⁿ` and integrable there, then for `y ∈ x₀ + (-r/2, r/2)ⁿ`,
`‖Dw(y)‖ ≤ (M₁/Z) (4/r)^(n+1) ∫_{cube} |w|`. -/
theorem norm_fderiv_le_core [NeZero n] {w : E n → ℝ} {x₀ : E n} {r : ℝ} (hr : 0 < r)
    (hw : InnerProductSpace.HarmonicOnNhd w (cube x₀ r))
    (hint : IntegrableOn w (cube x₀ r)) {y : E n} (hy : y ∈ cube x₀ (r / 2)) :
    ‖fderiv ℝ w y‖ ≤
      bumpBound1 n / bumpMass n * ((r / 4)⁻¹) ^ (n + 1) * ∫ x in cube x₀ r, ‖w x‖ := by
  obtain ⟨ft, hft_int, hint_le, hrep⟩ := exists_smoothed_rep hr hw hint
  set R : ℝ := r / 4 with hRdef
  have hR : 0 < R := by positivity
  have hZ := bumpMass_pos (n := n)
  set c₀ : ℝ := (R ^ n * bumpMass n)⁻¹ with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  have hEq : w =ᶠ[𝓝 y] smoothed R ft :=
    Filter.eventually_of_mem ((isOpen_cube x₀ _).mem_nhds hy) hrep
  rw [hEq.fderiv_eq]
  refine (norm_fderiv_smoothed_le hft_int hR (fun z => norm_iteratedFDeriv_one_bump_le z)
    y).trans ?_
  calc bumpBound1 n * R⁻¹ * ∫ x, ‖ft x‖
      ≤ bumpBound1 n * R⁻¹ * (c₀ * ∫ x in cube x₀ r, ‖w x‖) := by
        refine mul_le_mul_of_nonneg_left hint_le ?_
        have := bumpBound1_nonneg n
        positivity
    _ = bumpBound1 n / bumpMass n * (R⁻¹) ^ (n + 1) * ∫ x in cube x₀ r, ‖w x‖ := by
        rw [hc₀, mul_inv, ← inv_pow, pow_succ]; ring

end Main

section Final

variable {n : ℕ}

lemma laplacian_affine (ℓ : E n →L[ℝ] ℝ) (c : ℝ) (x : E n) :
    Laplacian.laplacian (fun z : E n => ℓ z + c) x = 0 := by
  have h1 : fderiv ℝ (fun z : E n => ℓ z + c) = fun _ => ℓ := by
    ext z : 1
    rw [fderiv_add_const, ℓ.fderiv]
  rw [laplacian_eq_sum, h1]
  simp

lemma harmonicOnNhd_affine (ℓ : E n →L[ℝ] ℝ) (c : ℝ) (s : Set (E n)) :
    InnerProductSpace.HarmonicOnNhd (fun z : E n => ℓ z + c) s := by
  intro x _
  refine ⟨(ℓ.contDiff.add contDiff_const).contDiffAt, ?_⟩
  exact Eventually.of_forall fun z => laplacian_affine ℓ c z


/-- The constant `C(n)` in the interior estimate. -/
noncomputable def hessConst (n : ℕ) : ℝ := bumpBound n / bumpMass n * 4 ^ (n + 2) * 2 ^ n

lemma hessConst_nonneg (n : ℕ) : 0 ≤ hessConst n := by
  unfold hessConst
  have h1 := bumpBound_nonneg n
  have h2 : 0 ≤ bumpMass n := integral_nonneg bump_nonneg
  positivity

/-- **Interior estimate for harmonic functions** (`n ≥ 1` version, hypotheses on the open cube):
if `w` is harmonic at every point of the open cube `x₀ + (-r, r)ⁿ`, `w - (ℓ + c)` is integrable
there, then for `y ∈ x₀ + (-r/2, r/2)ⁿ`,
`‖D²w(y)‖ ≤ C(n) r⁻² ⨍_{cube} |w - (ℓ + c)|`. -/
theorem norm_fderiv_fderiv_le_open [NeZero n] {w : E n → ℝ} {x₀ : E n} {r : ℝ} (hr : 0 < r)
    (hw : InnerProductSpace.HarmonicOnNhd w (cube x₀ r)) (ℓ : E n →L[ℝ] ℝ) (c : ℝ)
    (hint : IntegrableOn (fun x => w x - (ℓ x + c)) (cube x₀ r)) {y : E n}
    (hy : y ∈ cube x₀ (r / 2)) :
    ‖fderiv ℝ (fderiv ℝ w) y‖ ≤
      hessConst n * (r ^ 2)⁻¹ * ⨍ x in cube x₀ r, |w x - (ℓ x + c)| := by
  set u : E n → ℝ := fun x => w x - (ℓ x + c) with hu
  have hharm : InnerProductSpace.HarmonicOnNhd u (cube x₀ r) :=
    hw.sub (harmonicOnNhd_affine ℓ c _)
  have hcore := norm_fderiv_fderiv_le_core hr hharm hint hy
  -- `D²u = D²w`
  have hdiff : ∀ x ∈ cube x₀ r, DifferentiableAt ℝ w x := fun x hx =>
    ((hw x hx).1.differentiableAt (by simp))
  have h1 : fderiv ℝ u =ᶠ[𝓝 y] fun x => fderiv ℝ w x - ℓ := by
    filter_upwards [(isOpen_cube x₀ r).mem_nhds (by
      intro i; have := hy i; rw [abs_lt] at this ⊢; constructor <;> linarith [this.1, this.2] :
      y ∈ cube x₀ r)] with x hx
    simp only [hu]
    rw [fderiv_fun_sub (hdiff x hx) (ℓ.differentiableAt.add_const c), fderiv_add_const, ℓ.fderiv]
  have hw2 : DifferentiableAt ℝ (fderiv ℝ w) y := by
    have hy' : y ∈ cube x₀ r := by
      intro i; have := hy i; rw [abs_lt] at this ⊢; constructor <;> linarith [this.1, this.2]
    exact ((hw y hy').1.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h2 : fderiv ℝ (fderiv ℝ u) y = fderiv ℝ (fderiv ℝ w) y := by
    rw [h1.fderiv_eq, fderiv_sub_const]
  rw [h2] at hcore
  refine hcore.trans (le_of_eq ?_)
  -- average
  have hvol : (volume : Measure (E n)).real (cube x₀ r) = (2 * r) ^ n := by
    simpa [Measure.real] using volume_cube_toReal x₀ hr.le
  rw [setAverage_eq, hvol, smul_eq_mul]
  have hrn : (0 : ℝ) < (2 * r) ^ n := by positivity
  have key : ((r / 4)⁻¹) ^ (n + 2) * (2 * r) ^ n = 4 ^ (n + 2) * 2 ^ n * (r ^ 2)⁻¹ := by
    rw [inv_div, div_pow, mul_pow]
    field_simp
    ring
  calc bumpBound n / bumpMass n * ((r / 4)⁻¹) ^ (n + 2) * ∫ x in cube x₀ r, ‖u x‖
      = bumpBound n / bumpMass n * (((r / 4)⁻¹) ^ (n + 2) * (2 * r) ^ n) *
          ((2 * r) ^ n)⁻¹ * ∫ x in cube x₀ r, ‖u x‖ := by
        field_simp
    _ = _ := by
        rw [key, hessConst]
        simp only [Real.norm_eq_abs, hu]
        ring

/-- **Interior estimate for harmonic functions.**  There is a constant `C(n)` (namely
`hessConst n`, depending only on `n`) such that: if `w : ℝⁿ → ℝ` is harmonic (`C²`,
`Δw = 0` near every point) on the closed cube `x₀ + [-r, r]ⁿ`, and `a = ℓ + c` is any affine
function, then for every `y ∈ x₀ + (-r/2, r/2)ⁿ`,
`‖D²w(y)‖ ≤ C(n) r⁻² ⨍_{x₀ + (-r,r)ⁿ} |w - a| dx`
(operator norm of the second Fréchet derivative). -/
theorem norm_fderiv_fderiv_le_of_harmonic_cube {w : E n → ℝ} {x₀ : E n} {r : ℝ} (hr : 0 < r)
    (hw : InnerProductSpace.HarmonicOnNhd w (ccube x₀ r)) (ℓ : E n →L[ℝ] ℝ) (c : ℝ)
    {y : E n} (hy : y ∈ cube x₀ (r / 2)) :
    ‖fderiv ℝ (fderiv ℝ w) y‖ ≤
      hessConst n * (r ^ 2)⁻¹ * ⨍ x in cube x₀ r, |w x - (ℓ x + c)| := by
  by_cases hn : n = 0
  · subst hn
    have h0 : fderiv ℝ (fderiv ℝ w) y = 0 := by
      ext v u
      simp [Subsingleton.elim v 0]
    have hA : 0 ≤ ⨍ x in cube x₀ r, |w x - (ℓ x + c)| := by
      rw [setAverage_eq]
      exact smul_nonneg (by positivity) (integral_nonneg fun x => abs_nonneg _)
    have := hessConst_nonneg 0
    calc ‖fderiv ℝ (fderiv ℝ w) y‖ = 0 := by simp [h0]
      _ ≤ _ := by positivity
  · have : NeZero n := ⟨hn⟩
    have hcont : ContinuousOn (fun x => w x - (ℓ x + c)) (ccube x₀ r) :=
      hw.continuousOn.sub (ℓ.continuous.add continuous_const).continuousOn
    have hint : IntegrableOn (fun x => w x - (ℓ x + c)) (cube x₀ r) :=
      (hcont.integrableOn_compact (isCompact_ccube x₀ r)).mono_set (cube_subset_ccube x₀ r)
    exact norm_fderiv_fderiv_le_open hr (hw.mono (cube_subset_ccube x₀ r)) ℓ c hint hy

end Final

end Harmonic
end Rigidity
