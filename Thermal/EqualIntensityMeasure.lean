/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.EqualDiskMoments
public import Thermal.GibbsWeight

@[expose] public section

/-!
# Continuous test functions for the summed marginal
-/

open MeasureTheory
open scoped ComplexConjugate Real

noncomputable section

namespace Thermal.Rational

variable {n : ℕ} {ν : Measure Circle} [IsFiniteMeasure ν]
    {P : (Fin n → Circle) → ℝ} {ρ : Circle → ℝ}

/-- Test the summed marginal against continuous real functions. -/
theorem marginal_of_tests (hP : Continuous P) (hp : ∀ x, 0 ≤ P x)
    (hr : Continuous ρ) (h0 : ∀ z, 0 ≤ ρ z)
    (ht : ∀ h : Circle → ℝ, Continuous h →
      (∫ x, P x * (∑ i, h (x i)) ∂Measure.pi (fun _ : Fin n => ν)) =
      ∫ z, ρ z * h z ∂ν) : HasSummedMarginal (Measure.pi fun _ : Fin n => ν) ν P ρ := by
  let μ := Measure.pi (fun _ : Fin n => ν)
  let M := μ.withDensity fun x => ENNReal.ofReal (P x)
  let := isFiniteMeasure_withDensity_ofReal
    (hP.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)).hasFiniteIntegral
  let := isFiniteMeasure_withDensity_ofReal
    (hr.integrable_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _)).hasFiniteIntegral
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro h
  have hi (i : Fin n) : Integrable (fun x => h (x i)) M :=
    (h.continuous.comp (continuous_apply i)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hj (i : Fin n) : Integrable (fun z => h z) (M.map (fun x => x i)) :=
    h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum_measure (fun i _ => hj i)]
  have he (i : Fin n) : (∫ z, h z ∂M.map (fun x => x i)) = ∫ x, h (x i) ∂M :=
    integral_map (measurable_pi_apply i).aemeasurable h.continuous.aestronglyMeasurable
  simp_rw [he]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  unfold M
  rw [integral_withDensity_eq_integral_toReal_smul hP.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul hr.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simpa only [ENNReal.toReal_ofReal (hp _), ENNReal.toReal_ofReal (h0 _), smul_eq_mul] using
    ht h h.continuous

end Thermal.Rational
