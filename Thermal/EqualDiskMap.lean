/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.EqualDiskMeasure

@[expose] public section

/-!
# The Poisson change of variables
-/

open MeasureTheory Real Set Filter Topology
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Mobius

variable {a : ℂ}

/-- Holomorphic disk automorphism carrying the conjugate center to zero. -/
def phi (a z : ℂ) : ℂ := (z - conj a) / (1 - a * z)

/-- The boundary values of the automorphism lie on the unit circle. -/
def shift (ha : ‖a‖ < 1) (z : Circle) : Circle := ⟨phi a z, by
  change phi a z ∈ Metric.sphere (0 : ℂ) 1
  rw [Metric.mem_sphere, dist_zero_right]
  rw [phi, norm_div, norm_numerator, div_self (norm_ne_zero_iff.mpr
    (denominator ha (Circle.norm_coe z).le))]⟩

theorem shift_continuous (ha : ‖a‖ < 1) : Continuous (shift ha) := by
  have hc : Continuous (fun z : Circle => (z : ℂ) - conj a) := by fun_prop
  have hd : Continuous (fun z : Circle => 1 - a * (z : ℂ)) := by fun_prop
  have hf : Continuous (fun z : Circle => phi a z) := hc.div hd
    (fun z => denominator ha (Circle.norm_coe z).le)
  exact hf.subtype_mk _

private theorem analytic_power (ha : ‖a‖ < 1) (k : ℕ) :
    DiffContOnCl ℂ (fun w => phi a w ^ k) (Metric.ball 0 1) := by
  apply DifferentiableOn.diffContOnCl
  rw [closure_ball _ one_ne_zero]
  have hc : DifferentiableOn ℂ (fun z : ℂ => z - conj a) (Metric.closedBall 0 1) := by fun_prop
  have hd : DifferentiableOn ℂ (fun z : ℂ => 1 - a * z) (Metric.closedBall 0 1) := by fun_prop
  exact (hc.div hd fun z hz =>
    denominator ha (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz)).pow k

variable (ν : Measure Circle) [ν.IsHaarMeasure]

omit [ν.IsHaarMeasure] in
theorem K_int [IsFiniteMeasure ν] (ha : ‖a‖ < 1) : Integrable (K a) ν :=
  (K_continuous ha).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [ν.IsHaarMeasure] in
theorem finite_kernel [IsFiniteMeasure ν] (ha : ‖a‖ < 1) :
    IsFiniteMeasure (ν.withDensity fun z => ENNReal.ofReal (K a z)) :=
  isFiniteMeasure_withDensity_ofReal (K_int ν ha).hasFiniteIntegral

/-- The automorphism carries its Poisson density back to arc length.
Testing analytic powers suffices for this change of variables. -/
theorem map_kernel (ha : ‖a‖ < 1) :
    (ν.withDensity fun z => ENNReal.ofReal (K a z)).map (shift ha) = ν := by
  let := finite_kernel ν ha
  apply measure_ext
  intro k
  have hc : Continuous fun z : Circle => (z : ℂ)^k := by fun_prop
  rw [integral_map (shift_continuous ha).measurable.aemeasurable hc.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (K_continuous ha).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  have hh := formula ν h0 (f := fun w => w^k) (differentiable_id.pow k).diffContOnCl
  have hz (z : Circle) : K 0 z = 1 := by simp [K]
  simp only [hz, one_smul, map_zero] at hh
  simp only [ENNReal.toReal_ofReal (K_pos ha _).le]
  exact (formula ν ha (analytic_power ha k)).trans (by simpa [phi] using hh.symm)

end Thermal.Mobius
