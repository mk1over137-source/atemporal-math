/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Assisted by OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.EqualDiskMap
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

/-!
# Conformal centring for the circular marginal

The Douady–Earle field, with the parameter conjugated to agree with
`Thermal.Mobius.shift`, gives a centred frame. Compare Tau Ceti's
`MeasureTheory.Measure.existsUnique_circle_conformalBarycenter`.
Here existence follows from uniqueness of lifts along the exponential covering.
-/

open MeasureTheory Metric Set
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Mobius

private theorem disk_zero (f : ℂ → ℂ) (hf : Continuous f)
    (hb : ∀ w : ℂ, ‖w‖ = 1 → f w = w) :
    ∃ w : ℂ, ‖w‖ < 1 ∧ f w = 0 := by
  by_contra! h
  let D := closedBall (0 : ℂ) 1
  have hD : Convex ℝ D := convex_closedBall _ _
  let e : ℝ → D := fun t => ⟨Complex.exp (t * Complex.I), by
    rw [mem_closedBall, dist_zero_right, Complex.norm_exp_ofReal_mul_I]⟩
  have hc : Continuous e := by unfold e; fun_prop
  let F : C(D, ℂ) := ⟨fun z => f z, hf.comp continuous_subtypeVal⟩
  have hu (t : ℝ) : F (e t) = Complex.exp (t * Complex.I) :=
    hb _ (Complex.norm_exp_ofReal_mul_I t)
  have hne (z : D) : F z ∈ ({0} : Set ℂ)ᶜ := by
    change f z ≠ 0
    have hz : ‖(z : ℂ)‖ ≤ 1 := by simpa only [D, mem_closedBall, dist_zero_right] using z.property
    rcases hz.eq_or_lt with he | hl
    · rw [hb _ he]
      exact norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)
    · exact h _ hl
  let := hD.contractibleSpace ⟨e 0, (e 0).property⟩
  let := hD.locallyPathConnectedSpace
  have h0 : Complex.exp 0 = F (e 0) := by simp [hu]
  obtain ⟨g, ⟨hg0, hg⟩, _⟩ :=
    Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts F h0 hne
  have hl : (fun t : ℝ => g (e t)) = (fun t : ℝ => (t : ℂ) * Complex.I) := by
    apply Complex.isCoveringMap_exp.eq_of_comp_eq (g.continuous.comp hc) (by fun_prop) _ 0
    · simp [hg0]
    · funext t
      exact Subtype.ext ((congrFun hg (e t)).trans (hu t))
  have he : e (2 * Real.pi) = e 0 := by
    apply Subtype.ext
    simp [e, Complex.exp_two_pi_mul_I]
  have ht := congrFun hl (2 * Real.pi)
  simp [he, hg0, Real.pi_ne_zero, Complex.I_ne_zero] at ht


private theorem denominator_ae (μ : Measure Circle) [NullSingletonClass μ] (a : ℂ) :
    ∀ᵐ z : Circle ∂μ, 1 - a * (z : ℂ) ≠ 0 := by
  by_cases h : ∃ z : Circle, 1 - a * (z : ℂ) = 0
  · obtain ⟨y, hy⟩ := h
    have ha : a ≠ 0 := by rintro rfl; simp at hy
    filter_upwards [μ.ae_ne y] with z hz he
    exact hz (Circle.ext (mul_left_cancel₀ ha ((sub_eq_zero.mp he).symm.trans
      (sub_eq_zero.mp hy))))
  exact ae_of_all μ fun z hz => h ⟨z, hz⟩

private def field (μ : Measure Circle) (w : ℂ) := ∫ z, phi (conj w) z ∂μ

private theorem continuous_field (μ : Measure Circle) [IsFiniteMeasure μ]
    [NullSingletonClass μ] : Continuous (field μ) := by
  refine continuous_iff_continuousAt.mpr fun w => ?_
  unfold field
  refine continuousAt_of_dominated (bound := fun _ => (1 : ℝ))
    (.of_forall fun a => ?_) (.of_forall fun a => ?_) (integrable_const _) ?_
  · unfold phi
    exact ((Circle.measurable_coe.sub measurable_const).div
      (measurable_const.sub (measurable_const.mul Circle.measurable_coe))).aestronglyMeasurable
  · filter_upwards [denominator_ae μ (conj a)] with z hz
    rw [phi, norm_div, norm_numerator, div_self (norm_ne_zero_iff.mpr hz)]
  · filter_upwards [denominator_ae μ (conj w)] with z hz
    unfold phi
    have h₁ : Continuous fun u : ℂ => (z : ℂ) - conj (conj u) := by fun_prop
    have h₂ : Continuous fun u : ℂ => 1 - conj u * (z : ℂ) := by fun_prop
    exact h₁.continuousAt.div h₂.continuousAt hz

private theorem field_boundary (μ : Measure Circle) [NullSingletonClass μ] (w : ℂ)
    (hw : ‖w‖ = 1) : field μ w = -(μ.real univ : ℂ) * w := by
  have h : (fun z : Circle => phi (conj w) z) =ᵐ[μ] fun _ => -w := by
    filter_upwards [denominator_ae μ (conj w)] with z hz
    rw [phi, starRingEnd_self_apply, div_eq_iff hz]
    rw [neg_mul, mul_sub, mul_one, ← mul_assoc, Complex.mul_conj', hw]
    simp [sub_eq_add_neg]
  rw [field, integral_congr_ae h, integral_const, Complex.real_smul, mul_neg, neg_mul]

/-- A finite atomless measure has a centred image under a single disk shift.
There is no normalisation or positive-mass assumption. -/
theorem exists_shift_center (μ : Measure Circle) [IsFiniteMeasure μ] [NullSingletonClass μ] :
    ∃ (a : ℂ) (ha : ‖a‖ < 1), (∫ z, (shift ha z : ℂ) ∂μ) = 0 := by
  by_cases hm : μ = 0
  · exact ⟨0, by simp, by simp [hm]⟩
  have h : μ.real univ ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top μ univ)).mpr
    (Measure.measure_univ_ne_zero.mpr hm)
  have hd : -(μ.real univ : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr h)
  obtain ⟨w, hw, he⟩ := disk_zero (fun w => field μ w / -(μ.real univ : ℂ))
    ((continuous_field μ).div_const _) (fun w hw => by
      rw [field_boundary μ w hw, mul_div_cancel_left₀ _ hd])
  exact ⟨conj w, by simpa using hw, (div_eq_zero_iff.mp he).resolve_right hd⟩

/-- Vanishing first moment in a centred frame for a circular intensity. -/
theorem exists_density_center {ν : Measure Circle} [NullSingletonClass ν] {ρ : Circle → ℝ}
    (hint : Integrable ρ ν) (hn : ∀ z, 0 ≤ ρ z) :
    ∃ (a : ℂ) (ha : ‖a‖ < 1), (∫ z, ρ z • (shift ha z : ℂ) ∂ν) = 0 := by
  let := isFiniteMeasure_withDensity_ofReal hint.hasFiniteIntegral
  obtain ⟨a, ha, he⟩ := exists_shift_center (ν.withDensity fun z => ENNReal.ofReal (ρ z))
  rw [integral_withDensity_eq_integral_toReal_smul₀ hint.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at he
  exact ⟨a, ha, by simpa only [ENNReal.toReal_ofReal (hn _)] using he⟩

end Thermal.Mobius
