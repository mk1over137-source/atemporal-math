/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingMorrisCompact

@[expose] public section

/-!
# Two compact transforms from one symmetric beta measure

With common unnormalised density proportional to y^(δ−1)(1−y)^(δ−1),
the powers of y² and y(1−y) supply the numerator and denominator of
one Morris factor. No duplication identity or continuation is required.
-/

open MeasureTheory Real Set
open scoped ENNReal

noncomputable section

namespace Thermal.Stability.Rate.Leading.Morris

/-- Real beta integral, by the change from complex powers used in Thermal.DysonMoments. -/
theorem beta_value {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x : ℝ in Ioo 0 1, x ^ (a - 1) * (1 - x) ^ (b - 1)) =
      Gamma a * Gamma b / Gamma (a + b) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_div, Complex.ofReal_mul, ← Complex.Gamma_ofReal,
    ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, Complex.ofReal_add,
    ← Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa) (by simpa),
    Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.1.le,
    Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le)]
  push_cast
  rfl

/-- Realise a weighted integral as a compact transform. -/
theorem CompactTransform.weighted {X : Type*} [MeasurableSpace X]
    {F : ℝ → ℝ} (μ : Measure X) (f w : X → ℝ) (hf : Measurable f) (hw : Measurable w)
    (hi : Integrable w μ) {B : ℝ} (hb : ∀ᵐ x ∂μ, f x ∈ Icc 0 B)
    (hp : ∀ᵐ x ∂μ, 0 ≤ w x)
    (h : ∀ s : ℝ, -(1 / 2) < s → F s = ∫ x, w x * f x ^ s ∂μ) : CompactTransform F := by
  let _ := isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  refine .of_map (μ.withDensity fun x => ENNReal.ofReal (w x)) f hf (B := B) ?_ ?_
  · rw [ae_withDensity_iff hw.ennreal_ofReal]
    exact hb.mono fun _ hx _ => hx
  intro s hs
  rw [h s hs, integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (hp.mono fun _ hx => by simp only [ENNReal.toReal_ofReal hx, smul_eq_mul])

/-- Transform of y(1−y) in the common beta weight. -/
def symmetric (δ s : ℝ) : ℝ := Gamma (δ + s) * Gamma (δ + s) / Gamma (δ + s + (δ + s))

/-- Transform of y² in the same weight. -/
def doubled (δ s : ℝ) : ℝ := Gamma (δ + 2 * s) * Gamma δ / Gamma (δ + 2 * s + δ)

/-- The factor left by taking the quotient of the two transforms. -/
def ratio (δ s : ℝ) : ℝ := Gamma (δ + 2 * s) * Gamma δ / Gamma (δ + s) ^ 2

variable {δ s : ℝ}

private theorem common_beta {F : ℝ → ℝ} (hd : 1 ≤ δ) (f : ℝ → ℝ) (hf : Continuous f)
    (hb : ∀ x ∈ Ioo 0 1, f x ∈ Icc 0 1)
    (h : ∀ s : ℝ, -(1 / 2) < s →
      F s = ∫ x in Ioo 0 1, (x ^ (δ - 1) * (1 - x) ^ (δ - 1)) * f x ^ s) :
    CompactTransform F := by
  let w := fun x : ℝ => x ^ (δ - 1) * (1 - x) ^ (δ - 1)
  have hw : Continuous w :=
    (continuous_rpow_const (sub_nonneg.mpr hd)).mul
      ((continuous_rpow_const (sub_nonneg.mpr hd)).comp (continuous_const.sub continuous_id))
  refine .weighted (volume.restrict (Ioo 0 1)) f w hf.measurable hw.measurable
    ((hw.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
    (ae_restrict_of_forall_mem measurableSet_Ioo hb) ?_ h
  exact ae_restrict_of_forall_mem measurableSet_Ioo fun x hx =>
    mul_nonneg (rpow_nonneg hx.1.le _) (rpow_nonneg (sub_nonneg.mpr hx.2.le) _)

theorem symmetric_transform (hd : 1 ≤ δ) : CompactTransform (symmetric δ) := by
  refine common_beta hd (fun x => x * (1 - x)) (by fun_prop) ?_ ?_
  · intro x hx
    have hp := sub_nonneg.mpr hx.2.le
    exact ⟨mul_nonneg hx.1.le hp, (mul_le_of_le_one_right hx.1.le
      (sub_le_self _ hx.1.le)).trans hx.2.le⟩
  intro s hs
  have hp : 0 < δ + s := by linarith
  rw [symmetric, ← beta_value hp hp]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have hy := sub_pos.mpr hx.2
  rw [show δ + s - 1 = δ - 1 + s by ring, Real.mul_rpow hx.1.le hy.le,
    Real.rpow_add hx.1, Real.rpow_add hy]
  ring

theorem doubled_transform (hd : 1 ≤ δ) : CompactTransform (doubled δ) := by
  refine common_beta hd (fun x => x * x) (by fun_prop) ?_ ?_
  · intro x hx
    exact ⟨mul_nonneg hx.1.le hx.1.le, (mul_le_of_le_one_right hx.1.le hx.2.le).trans hx.2.le⟩
  intro s hs
  rw [doubled, ← beta_value (by linarith) (by linarith)]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  rw [show δ + 2 * s - 1 = (δ - 1 + s) + s by ring, Real.mul_rpow hx.1.le hx.1.le,
    Real.rpow_add hx.1, Real.rpow_add hx.1]
  ring

theorem symmetric_pos (hd : 1 ≤ δ) (hs : -(1 / 2) < s) : 0 < symmetric δ s := by
  have hp := Gamma_pos_of_pos (show 0 < δ + s by linarith)
  exact div_pos (mul_pos hp hp) (Gamma_pos_of_pos (by linarith))

theorem ratio_symmetric (hd : 1 ≤ δ) (hs : -(1 / 2) < s) :
    ratio δ s * symmetric δ s = doubled δ s := by
  have hp := Gamma_pos_of_pos (show 0 < δ + s by linarith)
  unfold symmetric doubled ratio
  rw [show δ + s + (δ + s) = δ + 2 * s + δ by ring, ← sq, ← mul_div_assoc,
    div_mul_cancel₀ _ (pow_pos hp 2).ne']

end Thermal.Stability.Rate.Leading.Morris
