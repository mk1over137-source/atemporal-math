/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.DysonReal

@[expose] public section

/-!
# Probability normalization of the circular reference measure
-/

open MeasureTheory Set Real

noncomputable section

namespace Thermal.Dyson

private theorem angle_factor (n : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    exp (-angleCost n γ) / ((2 * π) ^ (1 - γ)) ^ n *
      (Gamma (1 + γ * n) / Gamma (1 + γ) ^ n * (2 * π) ^ n) = 1 := by
  let Z := Gamma (1 + γ * n) / Gamma (1 + γ) ^ n
  have hp : 0 < Z := div_pos (Gamma_pos_of_pos (by positivity))
    (pow_pos (Gamma_pos_of_pos (by positivity)) n)
  have h : exp (angleCost n γ) = ((2 * π) ^ γ) ^ n * Z := by
    change exp (γ * n * log (2 * π) + log Z) = _
    rw [exp_add, exp_log hp, Real.rpow_def_of_pos two_pi_pos, ← Real.exp_natCast_mul,
      show γ * n * log (2 * π) = n * (log (2 * π) * γ) by ring]
  change _ * (Z * _) = _
  rw [exp_neg, h, div_eq_mul_inv, ← mul_inv, inv_mul_eq_div]
  apply (div_eq_one_iff_eq (by positivity)).mpr
  rw [mul_right_comm _ Z, ← mul_pow, ← Real.rpow_add two_pi_pos,
    add_sub_cancel, Real.rpow_one, mul_comm]

/-- The exact reference measure used in the free-energy reduction is a
probability for any Haar measure of total mass 2π. -/
theorem ensemble_probability (ν : Measure Circle) [ν.IsHaarMeasure]
    (hν : ν.real univ = 2 * π) (n : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    IsProbabilityMeasure (ensemble ν (chordProduct (n := n)) γ (angleCost n γ)) := by
  let c := exp (-angleCost n γ) / ((2 * π) ^ (1 - γ)) ^ n
  let W := fun z : Fin n → Circle => c * chordProduct z ^ (2 * γ)
  let μ := Measure.pi (fun _ : Fin n => ν)
  have hm : Measurable W := (Weighted.continuous_weight hγ).measurable.const_mul c
  have hp : 0 ≤ᵐ[μ] W := ae_of_all _ fun z =>
    mul_nonneg (by unfold c; positivity) (Real.rpow_nonneg (chordProduct_nonneg z) _)
  constructor
  rw [ensemble, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ENNReal.toReal_eq_one_iff]
  change (∫⁻ z, ENNReal.ofReal (W z) ∂μ).toReal = 1
  rw [← integral_eq_lintegral_of_nonneg_ae hp hm.aestronglyMeasurable]
  unfold W μ
  rw [integral_const_mul, integral ν n hγ, hν]
  exact angle_factor n hγ

end Thermal.Dyson
