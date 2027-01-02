/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingFillUniform

@[expose] public section

/-!
# Comparing the single-exit term with its independent error

Keep the exact mass from the one-point marginal. Only the difference
between the full one-point test and the unique-exit test is estimated
using independent labels.
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Fill


variable {ν : Measure Circle} [ν.IsHaarMeasure] {n : ℕ} {I : Set Circle}
  {u : Circle → ℝ} {a : ℂ} {γ : ℝ}

/-- Common mass in a single coordinate. -/
def overlapMass (ν : Measure Circle) (n : ℕ) (I : Set Circle) (a : ℂ) (u : Circle → ℝ) :=
  ∫ z, poissonP a z * stay I u (nominal n a) z ∂ν

/-- Surviving mass factor after removing events with another displaced coordinate. -/
def surviving (n : ℕ) (B q : ℝ) := 1 - B * (1 - q ^ (n - 1))

/-- Principal term and the price of excluding other exits. -/
def exitTest (I : Set Circle) (ha : ‖a‖ < 1) (γ B : ℝ) (u : Circle → ℝ)
    (i : Fin n) (y : Fin n → Circle) : ℝ :=
  ensembleAt n γ ha y * out I (y i) -
    B * (test (poissonP a) (out I) (fun _ => 1) i y -
      test (poissonP a) (out I) (stay I u (nominal n a)) i y)

theorem exitTest_le (hn : 0 < n) (ha : ‖a‖ < 1) (hu : ∀ z, 0 ≤ u z)
    (I : Set Circle) (γ B : ℝ) (i : Fin n) (y : Fin n → Circle)
    (h : ensembleAt n γ ha y ≤ B * prodLaw (poissonP a) y) :
    exitTest I ha γ B u i y ≤ ensembleAt n γ ha y * single I u (nominal n a) i y := by
  have ht := mul_le_mul_of_nonneg_right h
    (sub_nonneg.mpr (single_le I hu (nominal_pos hn ha) i y))
  rw [exitTest, test_one]
  change _ - B * (_ - prodLaw (poissonP a) y * single I u (nominal n a) i y) ≤ _
  linarith only [ht]

private theorem projection_mass (hν : ν.real univ = 2 * π) (ha : ‖a‖ < 1)
    (hγ : 0 ≤ γ) (hI : MeasurableSet I) (i : Fin n) :
    (∫ y, ensembleAt n γ ha y * out I (y i) ∂configBase ν n) =
      ∫ z, poissonP a z * out I z ∂ν := by
  have ho : Measurable (out I) := measurable_const.indicator hI.compl
  have he := congrArg (fun μ => ∫ z, out I z ∂μ) (ensembleAt_projection ν hν hγ ha i)
  rw [integral_map (measurable_pi_apply i).aemeasurable ho.aestronglyMeasurable,
    integral_law _ (ensembleAt_continuous n hγ ha).measurable (ensembleAt_nonneg γ ha),
    integral_law _ (poissonP_continuous ha).measurable (fun z => (poissonP_pos ha z).le)] at he
  exact he

theorem stay_integrable (ν : Measure Circle) [ν.IsHaarMeasure] (hn : 0 < n)
    (ha : ‖a‖ < 1) (hI : MeasurableSet I) (hu : Measurable u) (hp : ∀ z, 0 ≤ u z) :
    Integrable (fun z => poissonP a z * stay I u (nominal n a) z) ν := by
  have ht : Measurable (stay I u (nominal n a)) :=
    (keep_measurable hu (nominal_profile ν n ha).meas).indicator hI
  apply (poissonP_int ha).mul_bdd ht.aestronglyMeasurable (c := 1)
  exact ae_of_all _ fun z => by
    have hz := stay_range I hp (nominal_pos hn ha) z
    rw [Real.norm_of_nonneg hz.1]
    exact hz.2

theorem out_integrable (ν : Measure Circle) [ν.IsHaarMeasure] (ha : ‖a‖ < 1)
    (hI : MeasurableSet I) :
    Integrable (fun z => poissonP a z * out I z) ν := by
  have ho : Measurable (out I) := measurable_const.indicator hI.compl
  apply (poissonP_int ha).mul_bdd ho.aestronglyMeasurable (c := 1)
  exact ae_of_all _ fun z => by
    rw [Real.norm_of_nonneg (out_nonneg I z)]
    exact out_le I z

theorem exitTest_integral (hν : ν.real univ = 2 * π) (hn : 0 < n) (ha : ‖a‖ < 1)
    (hγ : 0 ≤ γ) (hI : MeasurableSet I) (v : Profile ν u) (B : ℝ) (i : Fin n) :
    Integrable (exitTest I ha γ B u i) (configBase ν n) ∧
    (∫ y, exitTest I ha γ B u i y ∂configBase ν n) =
      (∫ z, poissonP a z * out I z ∂ν) * surviving n B (overlapMass ν n I a u) := by
  have ho : Measurable (out I) := measurable_const.indicator hI.compl
  have hp : Integrable (ensembleAt n γ ha) (configBase ν n) :=
    (ensembleAt_continuous n hγ ha).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hr : Integrable (fun y => ensembleAt n γ ha y * out I (y i)) (configBase ν n) :=
    hp.mul_bdd (ho.comp (measurable_pi_apply i)).aestronglyMeasurable
    (c := 1) (ae_of_all _ fun y => (Real.norm_of_nonneg (out_nonneg I (y i))).trans_le
      (out_le I (y i)))
  have ht := out_integrable ν ha hI
  have hj := test_integrable ht ((poissonP_int (ν := ν) ha).mul_const 1) i
  have hk := test_integrable ht (stay_integrable ν hn ha hI v.meas v.nn) i
  refine ⟨hr.sub ((hj.sub hk).const_mul B), ?_⟩
  unfold exitTest
  rw [integral_sub hr ((hj.sub' hk).const_mul B), projection_mass hν ha hγ hI i,
    integral_const_mul, integral_sub hj hk, test_integral, test_integral,
    integral_mul_const, poissonP_mass ν hν ha, one_mul, one_pow, mul_one]
  unfold surviving overlapMass
  ring

end Thermal.Stability.Rate.Leading.Fill
