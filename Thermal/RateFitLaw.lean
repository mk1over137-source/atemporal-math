/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateFitMap

@[expose] public section

/-!
# The linear moment test for two Poisson profiles
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open scoped ComplexConjugate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {a b : ℂ}

private theorem moment_form (hν : ν.real Set.univ = 2 * π) (ha : ‖a‖ < 1) :
    (∫ z : Circle, poissonP a z • (z : ℂ) ∂ν) = conj a := by
  have h := poissonP_first hν ha
  rw [integral_law ν (poissonP_continuous ha).measurable (fun z => (poissonP_pos ha z).le)] at h
  exact h

private theorem moment_exists (ν : Measure Circle) [ν.IsHaarMeasure] (ha : ‖a‖ < 1) :
    Integrable (fun z : Circle => poissonP a z • (z : ℂ)) ν := by
  have h : Continuous (fun z : Circle => (z : ℂ)) := by fun_prop
  exact ((poissonP_continuous ha).smul h).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem poissonP_distance (hν : ν.real Set.univ = 2 * π) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    ‖a - b‖ ≤ ∫ z, |poissonP a z - poissonP b z| ∂ν := by
  have h := norm_integral_le_integral_norm
    (fun z : Circle => poissonP a z • (z : ℂ) - poissonP b z • (z : ℂ)) (μ := ν)
  rw [integral_sub (moment_exists ν ha) (moment_exists ν hb), moment_form hν ha,
    moment_form hν hb, ← map_sub, Complex.norm_conj] at h
  simpa only [← sub_smul, norm_smul, Circle.norm_coe, Real.norm_eq_abs, mul_one] using h

end Thermal.Stability.Rate
