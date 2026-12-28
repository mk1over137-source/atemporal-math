-- Modified for the FCC project. Lean 4.37 compatibility and proof or lint changes.
/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.Basic
import Sobolev.DeGiorgi.SobolevSpace

/-!
# Auxiliary lemmas for the harmonic split: Poincaré inequality for test functions

For `Ω` contained in a ball `B_R(0)`, every `φ ∈ C_c^∞(Ω)` satisfies
`∫_Ω φ² ≤ 4 R² ∫_Ω (∂₀ φ)²` (valid in every dimension `d ≥ 1`; proved by integrating
`∂₀ (x₀) · φ²` by parts).

The code was written by Claude Sonnet 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set Metric


noncomputable section

namespace Rigidity.HarmonicSplit

variable {d : ℕ} [NeZero d]

/-- Test functions on `Ω`: smooth, compactly supported with support in `Ω`. -/
def IsTest (Ω : Set (E d)) (φ : E d → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

omit [NeZero d] in
lemma IsTest.zero_of_notMem {Ω : Set (E d)} {φ : E d → ℝ} (h : IsTest Ω φ) {x : E d}
    (hx : x ∉ Ω) : φ x = 0 := by
  by_contra h0
  exact hx (h.2.2 (subset_tsupport _ h0))

omit [NeZero d] in
lemma IsTest.pd_cont {Ω : Set (E d)} {φ : E d → ℝ} (h : IsTest Ω φ) (i : Fin d) :
    Continuous fun x => fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) :=
  (h.1.continuous_fderiv (by simp)).clm_apply continuous_const

omit [NeZero d] in
lemma IsTest.pd_compact {Ω : Set (E d)} {φ : E d → ℝ} (h : IsTest Ω φ) (i : Fin d) :
    HasCompactSupport fun x => fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) :=
  h.2.1.fderiv_apply ℝ _

omit [NeZero d] in
lemma IsTest.pd_zero_of_notMem {Ω : Set (E d)} {φ : E d → ℝ} (h : IsTest Ω φ) (i : Fin d)
    {x : E d} (hx : x ∉ Ω) : fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) = 0 := by
  have : x ∉ tsupport φ := fun h' => hx (h.2.2 h')
  rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) this]; rfl

omit [NeZero d] in
lemma IsTest.zero (Ω : Set (E d)) : IsTest Ω (0 : E d → ℝ) := by
  refine ⟨contDiff_const, ?_, ?_⟩
  · exact HasCompactSupport.zero
  · simp

omit [NeZero d] in
lemma IsTest.add {Ω : Set (E d)} {φ ψ : E d → ℝ} (h : IsTest Ω φ) (k : IsTest Ω ψ) :
    IsTest Ω (φ + ψ) :=
  ⟨h.1.add k.1, h.2.1.add k.2.1, (tsupport_add φ ψ).trans (union_subset h.2.2 k.2.2)⟩

omit [NeZero d] in
lemma IsTest.smul {Ω : Set (E d)} {φ : E d → ℝ} (h : IsTest Ω φ) (c : ℝ) :
    IsTest Ω (c • φ) :=
  ⟨contDiff_const.smul h.1, h.2.1.smul_left,
    (tsupport_smul_subset_right (fun _ : E d => c) φ).trans h.2.2⟩

omit [NeZero d] in
lemma IsTest.sub {Ω : Set (E d)} {φ ψ : E d → ℝ} (h : IsTest Ω φ) (k : IsTest Ω ψ) :
    IsTest Ω (φ - ψ) := by
  have := h.add (k.smul (-1))
  convert this using 1
  ext x; simp [sub_eq_add_neg]

omit [NeZero d] in
lemma fderiv_apply_add {φ ψ : E d → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) φ) (k : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (x v : E d) : fderiv ℝ (φ + ψ) x v = fderiv ℝ φ x v + fderiv ℝ ψ x v := by
  rw [fderiv_add (h.differentiable (by simp) x) (k.differentiable (by simp) x)]; rfl

omit [NeZero d] in
lemma fderiv_apply_sub {φ ψ : E d → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) φ) (k : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (x v : E d) : fderiv ℝ (φ - ψ) x v = fderiv ℝ φ x v - fderiv ℝ ψ x v := by
  rw [fderiv_sub (h.differentiable (by simp) x) (k.differentiable (by simp) x)]; rfl

omit [NeZero d] in
lemma fderiv_apply_smul {φ : E d → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) φ) (c : ℝ) (x v : E d) :
    fderiv ℝ (c • φ) x v = c * fderiv ℝ φ x v := by
  rw [fderiv_const_smul (h.differentiable (by simp) x)]; rfl

/-- Poincaré inequality for test functions on a set contained in `B_R(0)`. -/
theorem poincare_test {Ω : Set (E d)} {R : ℝ} (hΩ : Ω ⊆ closedBall 0 R)
    {φ : E d → ℝ} (h : IsTest Ω φ) :
    ∫ x in Ω, φ x ^ 2 ≤
      4 * R ^ 2 * ∫ x in Ω, (fderiv ℝ φ x (EuclideanSpace.single (0 : Fin d) (1 : ℝ))) ^ 2 := by
  set e0 : E d := EuclideanSpace.single (0 : Fin d) (1 : ℝ) with he0
  set p : E d → ℝ := fun x => fderiv ℝ φ x e0 with hp
  have hpc : Continuous p := h.pd_cont 0
  have hpk : HasCompactSupport p := h.pd_compact 0
  have hφc : Continuous φ := h.1.continuous
  have hφk := h.2.1
  have hint1 : ∫ x in Ω, φ x ^ 2 = ∫ x, φ x ^ 2 := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx; simp [h.zero_of_notMem hx]
  have hint2 : ∫ x in Ω, p x ^ 2 = ∫ x, p x ^ 2 := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx; simpa [hp, he0] using h.pd_zero_of_notMem 0 hx
  change ∫ x in Ω, φ x ^ 2 ≤ 4 * R ^ 2 * ∫ x in Ω, p x ^ 2
  rw [hint1, hint2]
  have hφ2k : HasCompactSupport (fun x => φ x ^ 2) :=
    hφk.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have hp2k : HasCompactSupport (fun x => p x ^ 2) :=
    hpk.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have iφ2 : Integrable (fun x => φ x ^ 2) :=
    Continuous.integrable_of_hasCompactSupport (hφc.pow 2) hφ2k
  have ip2 : Integrable (fun x => p x ^ 2) :=
    Continuous.integrable_of_hasCompactSupport (hpc.pow 2) hp2k
  -- integration by parts
  let f : E d → ℝ := ⇑(EuclideanSpace.proj (0 : Fin d) : E d →L[ℝ] ℝ)
  have hf : ContDiff ℝ 1 f := (EuclideanSpace.proj (0 : Fin d) : E d →L[ℝ] ℝ).contDiff
  have hweak := DeGiorgi.HasWeakPartialDeriv.of_contDiff (Ω := Set.univ) (i := (0 : Fin d))
    isOpen_univ hf
  have hg : ContDiff ℝ (⊤ : ℕ∞) (fun x => φ x ^ 2) := h.1.pow 2
  have hgk : HasCompactSupport (fun x => φ x ^ 2) := hφ2k
  have key := hweak (fun x => φ x ^ 2) hg hgk (by simp)
  simp only [Measure.restrict_univ, ← he0] at key
  have hfd : ∀ x, fderiv ℝ f x e0 = 1 := by
    intro x
    simp only [f]
    rw [ContinuousLinearMap.fderiv]
    simp [he0]
  have hgd : ∀ x, fderiv ℝ (fun x => φ x ^ 2) x e0 = 2 * φ x * p x := by
    intro x
    have := ((h.1.differentiable (by simp) x).hasFDerivAt.pow 2).fderiv
    rw [this]
    simp [hp]
  simp only [hfd, hgd, one_mul] at key
  have hI : ∫ x, φ x ^ 2 = ∫ x, -(f x * (2 * φ x * p x)) := by
    rw [integral_neg, key, neg_neg]
  have hpt : ∀ x, -(f x * (2 * φ x * p x)) ≤ φ x ^ 2 / 2 + 2 * R ^ 2 * p x ^ 2 := by
    intro x
    by_cases hx : x ∈ Ω
    · have hxn : |f x| ≤ R := by
        have := hΩ hx
        rw [mem_closedBall, dist_zero_right] at this
        have h2 : |x 0| ≤ ‖x‖ := by
          have := PiLp.norm_apply_le x (0 : Fin d)
          simpa using this
        simpa [f] using h2.trans this
      have h3 : f x ^ 2 ≤ R ^ 2 := by
        have := sq_le_sq' (abs_le.mp hxn).1 (abs_le.mp hxn).2
        simpa using this
      nlinarith [sq_nonneg (φ x + 2 * f x * p x), mul_nonneg (sub_nonneg.mpr h3) (sq_nonneg (p x))]
    · rw [h.zero_of_notMem hx]
      nlinarith [sq_nonneg (p x), sq_nonneg R]
  have hmono : ∫ x, -(f x * (2 * φ x * p x)) ≤ ∫ x, (φ x ^ 2 / 2 + 2 * R ^ 2 * p x ^ 2) := by
    refine integral_mono ?_ ((iφ2.div_const 2).add (ip2.const_mul _)) hpt
    have hfc : Continuous f := (EuclideanSpace.proj (0 : Fin d) : E d →L[ℝ] ℝ).continuous
    refine Continuous.integrable_of_hasCompactSupport ?_ (hφk.mono ?_)
    · exact (hfc.mul ((continuous_const.mul hφc).mul hpc)).neg
    · intro x hx
      by_contra hne
      exact hx (by simp [Function.notMem_support.mp hne])
  have hsum : ∫ x, (φ x ^ 2 / 2 + 2 * R ^ 2 * p x ^ 2) =
      (∫ x, φ x ^ 2) / 2 + 2 * R ^ 2 * ∫ x, p x ^ 2 := by
    rw [integral_add (iφ2.div_const 2) (ip2.const_mul _), integral_div, integral_const_mul]
  rw [hsum] at hmono
  linarith

end Rigidity.HarmonicSplit
