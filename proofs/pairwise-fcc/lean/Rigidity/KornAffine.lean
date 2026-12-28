/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.Korn

/-!
# Korn's inequality (Theorem 2.1), affine variant (2.2), `p = 2`

With `a(x)ⱼ = ∑ᵢ Aᵢⱼ xᵢ + bⱼ` (so that `∂ᵢ aⱼ = Aᵢⱼ`, matching `Gᵢⱼ = ∂ᵢ uⱼ`), `A` skew:
`∫_Ω |u - a|² ≤ C diam(Ω)² ∫_Ω |Eu|²` and `∫_Ω |Du - A|² ≤ C ∫_Ω |Eu|²`, `C = C(n, L, R)`.
Proof: `KornProof.korn` for `A`, then the Poincaré inequality
(`Sobolev.poincare_lipschitzSet_sobolev_vector`) for `u - Ax`, whose weak partials are `G - A`.

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set Metric
open scoped ENNReal NNReal

noncomputable section

namespace Rigidity.KornProof

variable {d : ℕ}

/-- A locally integrable function on `Ω` times a compactly supported continuous function with
topological support in `Ω` is integrable on `Ω`. -/
private lemma integrable_mul_of_locallyIntegrableOn {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {g φ : E d → ℝ} (hg : LocallyIntegrableOn g Ω) (hφ : Continuous φ)
    (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ Ω) :
    Integrable (fun x => g x * φ x) (volume.restrict Ω) := by
  have hK : IntegrableOn g (tsupport φ) := hg.integrableOn_compact_subset hφ_sub hφ_supp
  have hK' : IntegrableOn (fun x => g x * φ x) (tsupport φ) :=
    hK.mul_continuousOn hφ.continuousOn hφ_supp
  refine hK'.of_forall_sdiff_eq_zero hΩ.measurableSet ?_
  intro x hx
  simp [image_eq_zero_of_notMem_tsupport hx.2]

/-- Weak partial derivatives of a difference. -/
lemma hasWeakPartialDeriv_sub {Ω : Set (E d)} (hΩ : IsOpen Ω) {i : Fin d}
    {f₁ f₂ g₁ g₂ : E d → ℝ} (h₁ : DeGiorgi.HasWeakPartialDeriv i g₁ f₁ Ω)
    (h₂ : DeGiorgi.HasWeakPartialDeriv i g₂ f₂ Ω)
    (hf₁ : LocallyIntegrableOn f₁ Ω) (hf₂ : LocallyIntegrableOn f₂ Ω)
    (hg₁ : LocallyIntegrableOn g₁ Ω) (hg₂ : LocallyIntegrableOn g₂ Ω) :
    DeGiorgi.HasWeakPartialDeriv i (fun x => g₁ x - g₂ x) (fun x => f₁ x - f₂ x) Ω := by
  intro φ hφ hφs hφΩ
  have hdφ : Continuous fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφs : HasCompactSupport fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1) :=
    hφs.fderiv_apply (𝕜 := ℝ) _
  have hdφΩ : tsupport (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) ⊆ Ω :=
    (tsupport_fderiv_apply_subset ℝ _).trans hφΩ
  simp_rw [sub_mul]
  rw [integral_sub (integrable_mul_of_locallyIntegrableOn hΩ hf₁ hdφ hdφs hdφΩ)
      (integrable_mul_of_locallyIntegrableOn hΩ hf₂ hdφ hdφs hdφΩ),
    integral_sub (integrable_mul_of_locallyIntegrableOn hΩ hg₁ hφ.continuous hφs hφΩ)
      (integrable_mul_of_locallyIntegrableOn hΩ hg₂ hφ.continuous hφs hφΩ),
    h₁ φ hφ hφs hφΩ, h₂ φ hφ hφs hφΩ]
  ring

/-- `‖w‖ₑ² = ∑ⱼ wⱼ²` in `ℝ^k`. -/
lemma enorm_rpow_two_eq {ι : Type*} [Fintype ι] (w : EuclideanSpace ℝ ι) :
    ‖w‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∑ j, w j ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
    Real.rpow_two, EuclideanSpace.norm_sq_eq]
  simp_rw [Real.norm_eq_abs, sq_abs]

/-- The linear map `x ↦ ∑ᵢ Aᵢⱼ xᵢ`. -/
def linPart (A : Fin d → Fin d → ℝ) (j : Fin d) : E d →L[ℝ] ℝ :=
  ∑ i, A i j • EuclideanSpace.proj i

lemma linPart_apply (A : Fin d → Fin d → ℝ) (j : Fin d) (x : E d) :
    linPart A j x = ∑ i, A i j * x i := by
  simp [linPart]

lemma hasWeakPartialDeriv_linPart {Ω : Set (E d)} (hΩ : IsOpen Ω) (A : Fin d → Fin d → ℝ)
    (i j : Fin d) :
    DeGiorgi.HasWeakPartialDeriv i (fun _ => A i j) (fun x => linPart A j x) Ω := by
  have := DeGiorgi.HasWeakPartialDeriv.of_contDiff hΩ (i := i)
    (linPart A j).contDiff (f := fun x => linPart A j x)
  convert this using 2 with x
  rw [ContinuousLinearMap.fderiv, linPart_apply]
  simp

/-- **Korn's inequality** (Theorem 2.1, `p = 2`), affine variant `(2.2)` of the notes. -/
theorem korn_affine [NeZero d] (L : ℝ≥0) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (E d)), Sobolev.IsLipschitzSet L R Ω → IsPreconnected Ω →
      ∀ (u : E d → E d) (G : Fin d → Fin d → E d → ℝ),
        (∀ j, MemLp (fun x => u x j) 2 (volume.restrict Ω)) →
        (∀ i j, DeGiorgi.HasWeakPartialDeriv i (G i j) (fun x => u x j) Ω) →
        (∀ i j, MemLp (G i j) 2 (volume.restrict Ω)) →
        ∃ (A : Fin d → Fin d → ℝ) (b : E d), (∀ i j, A j i = -A i j) ∧
          ∫ x in Ω, ∑ j, (u x j - (∑ i, A i j * x i + b j)) ^ 2 ≤
            C * diam Ω ^ 2 * ∫ x in Ω, ∑ i, ∑ j, ((G i j x + G j i x) / 2) ^ 2 ∧
          ∫ x in Ω, ∑ i, ∑ j, (G i j x - A i j) ^ 2 ≤
            C * ∫ x in Ω, ∑ i, ∑ j, ((G i j x + G j i x) / 2) ^ 2 := by
  obtain ⟨C₀, hC₀, hK⟩ := korn (d := d) L R
  set Wc := Sobolev.weightedPoincareConst d 2 (max L 1) R with hWc
  have hWc_top : Wc ≠ ⊤ := Sobolev.weightedPoincareConst_ne_top one_le_two
  set W : ℝ := Wc.toReal with hW
  have hW0 : 0 ≤ W := ENNReal.toReal_nonneg
  refine ⟨max C₀ (d * W * C₀), le_max_of_le_left hC₀, ?_⟩
  intro Ω hL hconn u G hu hG hG2
  have hΩo := hL.isOpen
  have hb := hL.isBounded
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  obtain ⟨A, hAskew, hA⟩ := hK Ω hL hconn u G hu hG hG2
  set S := ∫ x in Ω, ∑ i, ∑ j, ((G i j x + G j i x) / 2) ^ 2 with hS
  have hS0 : 0 ≤ S := integral_nonneg fun x => by positivity
  -- the linear part is in `L²(Ω)`
  obtain ⟨r, hr⟩ := hb.subset_closedBall 0
  have hℓ : ∀ j, MemLp (fun x => linPart A j x) 2 (volume.restrict Ω) := fun j =>
    MemLp.of_bound (linPart A j).continuous.aestronglyMeasurable (‖linPart A j‖ * r)
      ((ae_restrict_iff' hΩo.measurableSet).2 (Filter.Eventually.of_forall fun x hx =>
        ((linPart A j).le_opNorm x).trans
          (mul_le_mul_of_nonneg_left (by simpa using hr hx) (norm_nonneg _))))
  have hloc : ∀ {f : E d → ℝ}, MemLp f 2 (volume.restrict Ω) → LocallyIntegrableOn f Ω :=
    fun hf => (show IntegrableOn _ Ω volume from hf.integrable one_le_two).locallyIntegrableOn
  have hK2 : ∀ {f : E d → ℝ}, MemLp f 2 (volume.restrict Ω) → ∀ K, K ⊆ Ω →
      MemLp f (ENNReal.ofReal 2) (volume.restrict K) := fun hf K hKΩ => by
    rw [ENNReal.ofReal_ofNat]
    exact hf.mono_measure (Measure.restrict_mono hKΩ le_rfl)
  -- `v = u - Ax` and its weak gradient `G - A`
  set v : E d → E d := fun x => WithLp.toLp 2 (fun j => u x j - linPart A j x) with hv
  set H : Fin d → E d → E d := fun j x => WithLp.toLp 2 (fun i => G i j x - A i j) with hH
  have hvL : ∀ j, MemLp (fun x => v x j) 2 (volume.restrict Ω) := fun j => (hu j).sub (hℓ j)
  have hHL : ∀ j i, MemLp (fun x => H j x i) 2 (volume.restrict Ω) := fun j i =>
    (hG2 i j).sub (memLp_const _)
  have hweak : ∀ j, DeGiorgi.HasWeakGrad (H j) (fun x => v x j) Ω := fun j i =>
    hasWeakPartialDeriv_sub hΩo (hG i j) (hasWeakPartialDeriv_linPart hΩo A i j) (hloc (hu j))
      (hloc (hℓ j)) (hloc (hG2 i j)) (hloc (memLp_const _))
  obtain ⟨a, ha⟩ := Sobolev.poincare_lipschitzSet_sobolev_vector (ι := Fin d) hL hconn
    one_le_two (u := v) (G := H) (fun K _ hKΩ j => hK2 (hvL j) K hKΩ)
    (fun K _ hKΩ j i => hK2 (hHL j i) K hKΩ) hweak
  refine ⟨A, a, hAskew, ?_, hA.trans (by gcongr; exact le_max_left _ _)⟩
  -- integrability
  set f : E d → ℝ := fun x => ∑ j, (u x j - (∑ i, A i j * x i + a j)) ^ 2 with hf
  have hfi : Integrable f (volume.restrict Ω) := integrable_finsetSum _ fun j _ => by
    have := ((hu j).sub ((hℓ j).add (memLp_const (a j)))).integrable_sq
    simpa only [Pi.sub_apply, Pi.add_apply, linPart_apply] using this
  have hgi : ∀ j, Integrable (fun x => ∑ i, (G i j x - A i j) ^ 2) (volume.restrict Ω) :=
    fun j => integrable_finsetSum _ fun i _ => ((hG2 i j).sub (memLp_const _)).integrable_sq
  -- rewrite the Poincaré inequality in terms of real integrals
  have hlhs : ∫⁻ y in Ω, ‖v y - a‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ x in Ω, f x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hfi
      (Filter.Eventually.of_forall fun x => by simp only [hf]; positivity)]
    refine lintegral_congr fun y => ?_
    rw [enorm_rpow_two_eq]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [hv, linPart_apply]
    ring
  have hrhs : ∀ j, ∫⁻ y in Ω, ‖H j y‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (∫ x in Ω, ∑ i, (G i j x - A i j) ^ 2) := fun j => by
    rw [ofReal_integral_eq_lintegral_ofReal (hgi j)
      (Filter.Eventually.of_forall fun x => by positivity)]
    refine lintegral_congr fun y => ?_
    rw [enorm_rpow_two_eq]
  simp_rw [hlhs, hrhs] at ha
  have hsum : ∑ j, ∫ x in Ω, ∑ i, (G i j x - A i j) ^ 2 =
      ∫ x in Ω, ∑ i, ∑ j, (G i j x - A i j) ^ 2 := by
    rw [← integral_finsetSum _ fun j _ => hgi j]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => Finset.sum_comm)
  have hreal : ∫ x in Ω, f x ≤
      d * W * diam Ω ^ 2 * ∫ x in Ω, ∑ i, ∑ j, (G i j x - A i j) ^ 2 := by
    have hne : (Fintype.card (Fin d) : ℝ≥0∞) ^ ((2 : ℝ) - 1) * Wc *
        ENNReal.ofReal (diam Ω) ^ (2 : ℝ) *
        ∑ j, ENNReal.ofReal (∫ x in Ω, ∑ i, (G i j x - A i j) ^ 2) ≠ ⊤ := by
      refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ hWc_top) ?_) ?_
      · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.natCast_ne_top _)
      · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
      · exact ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top
    have := ENNReal.toReal_mono hne ha
    rw [ENNReal.toReal_ofReal (integral_nonneg fun x => by simp only [hf]; positivity)] at this
    refine this.trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_sum
      (fun _ _ => ENNReal.ofReal_ne_top), ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal diam_nonneg, ← hsum]
    simp only [Fintype.card_fin, ENNReal.toReal_natCast]
    rw [Finset.sum_congr rfl fun j _ => ENNReal.toReal_ofReal
      (integral_nonneg fun x => by positivity)]
    norm_num [← hW]
  calc ∫ x in Ω, f x ≤ d * W * diam Ω ^ 2 * ∫ x in Ω, ∑ i, ∑ j, (G i j x - A i j) ^ 2 := hreal
    _ ≤ d * W * diam Ω ^ 2 * (C₀ * S) := by gcongr
    _ = (d * W * C₀) * diam Ω ^ 2 * S := by ring
    _ ≤ max C₀ (d * W * C₀) * diam Ω ^ 2 * S := by gcongr; exact le_max_right _ _


end Rigidity.KornProof
