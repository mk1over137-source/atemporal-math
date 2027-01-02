/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.SharpMarginal

@[expose] public section

/-!
# Equality for the circular ensemble in the Dyson branch

Cancellation of the logarithmic interaction against entropy is performed on
the set of collision-free configurations, which has full product measure.
-/

open MeasureTheory Real Set

noncomputable section

namespace Thermal.Sharp

variable {n : ℕ} {γ : ℝ}

/-- Logarithm of the normalization before the interaction factor. -/
def D (n : ℕ) (γ : ℝ) : ℝ :=
  -angleCost n γ - n * ((1 - γ) * log (2 * π))

theorem log_P (γ : ℝ) {x : Fin n → Circle} (hx : Function.Injective x) :
    log (P n γ x) = D n γ - 2 * γ * pairSum x := by
  have h := chordProduct_pos hx
  rw [P, log_mul (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_exp, log_pow, log_rpow two_pi_pos, log_rpow h, pairSum_eq hx, D]
  ring

variable (ν : Measure Circle) [ν.IsHaarMeasure]

omit [ν.IsHaarMeasure] in
theorem P_interaction [IsFiniteMeasure ν] [NullSingletonClass ν] (n : ℕ) (hγ : 0 < γ) :
    Integrable (fun x => P n γ x * pairSum x) (Measure.pi fun _ => ν) := by
  have hi := (P_continuous n hγ.le).integrable_of_hasCompactSupport
    (μ := Measure.pi fun _ => ν) (HasCompactSupport.of_compactSpace _)
  have h := ((hi.const_mul (D n γ)).sub (P_entropy ν n hγ.le)).div_const (2 * γ)
  refine h.congr ((distinct_ae ν).mono fun x hx => ?_)
  simp only [Pi.sub_apply, log_P γ hx]
  field_simp
  ring

variable (hν : ν.real univ = 2 * π)
include hν

theorem energy (n : ℕ) (hγ : 0 < γ) :
    let μ := Measure.pi fun _ : Fin n => ν
    2 * γ * (∫ x, P n γ x * pairSum x ∂μ) + (∫ x, P n γ x * log (P n γ x) ∂μ) = D n γ := by
  let _ := Weighted.haar_nullSingleton ν
  dsimp only
  conv_rhs => rw [← one_mul (D n γ), ← P_mass ν hν n hγ.le, ← integral_mul_const]
  rw [← integral_const_mul, ← integral_add ((P_interaction ν n hγ).const_mul (2 * γ))
    (P_entropy ν n hγ.le)]
  refine integral_congr_ae ((distinct_ae ν).mono fun x hx => ?_)
  dsimp only
  rw [log_P γ hx]
  ring

omit [ν.IsHaarMeasure] in
theorem entropy (hn : 0 < n) :
    (∫ y, ρ n y * log (ρ n y) ∂ν) = n * (log n - log (2 * π)) := by
  unfold ρ
  rw [integral_const, smul_eq_mul, hν, log_div (by positivity) two_pi_pos.ne']
  field_simp

/-- The Dyson constant is attained for the uniform one-body density by the
normalized circular law. The equality itself holds for all positive parameters. -/
theorem attains {n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : 0 < γ) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    let q := P n γ
    let r := ρ n
    Measurable r ∧ (∀ x, 0 ≤ r x) ∧ Measurable q ∧ (∀ x, 0 ≤ q x) ∧
    HasSummedMarginal μ ν q r ∧ (∫ x, q x ∂μ) = 1 ∧
    Integrable (fun x => q x * log (q x)) μ ∧
    Integrable (fun x => q x * pairSum x) μ ∧
    Integrable (fun y => r y * log (r y)) ν ∧
    γ * (∫ y, r y * circlePotential ν r y ∂ν) + (1 - γ) * (∫ y, r y * log (r y) ∂ν) -
      dysonCost n γ = 2 * γ * (∫ x, q x * pairSum x ∂μ) + ∫ x, q x * log (q x) ∂μ := by
  let _ := Weighted.haar_nullSingleton ν
  dsimp only
  refine ⟨measurable_const, fun _ => by unfold ρ; positivity, (P_continuous n hγ.le).measurable,
    P_nonneg n γ, marginal ν hν n hγ.le, P_mass ν hν n hγ.le, P_entropy ν n hγ.le,
    P_interaction ν n hγ, ?_, ?_⟩
  · unfold ρ
    exact integrable_const _
  · simp only [potential, mul_zero, integral_zero, energy ν hν n hγ, entropy ν hν hn,
      D, dysonCost]
    ring

end Thermal.Sharp
