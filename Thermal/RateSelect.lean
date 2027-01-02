/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCapMass

@[expose] public section

/-!
# Selecting a prescribed amount of surplus

Interpolate the densities at one common coefficient. Only the difference
of the two integrals is used. No support condition is needed.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Set

theorem fraction_of_difference {d u : ℝ} (hu : 0 ≤ u) (hd : u ≤ d) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t * d = u := by
  rcases (hu.trans hd).eq_or_lt with h | h
  · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
  exact ⟨u / d, div_nonneg hu h.le, (div_le_one h).2 hd, div_mul_cancel₀ _ h.ne'⟩

/-- B need only lie below J almost everywhere. The interpolated density
is pointwise nonnegative even for exceptional representatives. -/
theorem select_surplus {X : Type*} [MeasurableSpace X] {μ : Measure X} {B J : X → ℝ}
    (hm : Measurable B) (h₀ : ∀ z, 0 ≤ B z) (hi : Integrable B μ)
    (hm' : Measurable J) (h₁ : ∀ z, 0 ≤ J z) (hi' : Integrable J μ) (hb : B ≤ᵐ[μ] J)
    {u : ℝ} (hu : 0 ≤ u) (hd : (∫ z, B z ∂μ) + u ≤ ∫ z, J z ∂μ) :
    ∃ W : X → ℝ, Measurable W ∧ (∀ z, 0 ≤ W z) ∧ Integrable W μ ∧
      B ≤ᵐ[μ] W ∧ W ≤ᵐ[μ] J ∧ (∫ z, W z ∂μ) = (∫ z, B z ∂μ) + u := by
  obtain ⟨t, ht, ht', he⟩ := fraction_of_difference hu
    (show u ≤ (∫ z, J z ∂μ) - ∫ z, B z ∂μ by linarith)
  let W := fun z => B z + t * (J z - B z)
  have hW : Measurable W := hm.add (measurable_const.mul (hm'.sub hm))
  have hp (z) : 0 ≤ W z := by
    unfold W
    linarith [mul_nonneg (sub_nonneg.mpr ht') (h₀ z), mul_nonneg ht (h₁ z)]
  have hI : Integrable (fun z => J z - B z) μ := hi'.sub hi
  refine ⟨W, hW, hp, hi.add (hI.const_mul t), ?_, ?_, ?_⟩
  · exact hb.mono fun z hz => le_add_of_nonneg_right (mul_nonneg ht (sub_nonneg.mpr hz))
  · filter_upwards [hb] with z hz
    unfold W
    linarith [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hz)]
  · unfold W
    rw [integral_add hi (hI.const_mul t), integral_const_mul, integral_sub hi' hi, he]

variable {m n : ℕ} {a : ℂ} {ν : Measure Circle} {γ : ℝ} {σ s : Circle → ℝ}

theorem weight_measurable [ν.IsHaarMeasure] (n : ℕ) (hγ : 0 ≤ γ)
    (hp : Measurable σ) (hs : Measurable s) :
    Measurable (weight (n := n) ν γ σ s) := by
  have hc : Continuous (fun x : Fin n → Circle =>
      exp (-dysonCost n γ - γ * pairing ν σ σ) * chordProduct x ^ (2 * γ)) :=
    continuous_const.mul (Weighted.continuous_weight hγ)
  apply hc.measurable.mul
  refine Finset.measurable_fun_prod _ fun i _ => ?_
  have ht : Measurable (fun z => exp (2 * γ * circlePotential ν σ z)) :=
    (measurable_const.mul (Poisson.measurable_circlePotential ν hp)).exp
  exact (ht.mul (hs.pow_const (1 - γ))).comp (measurable_pi_apply i)

/-- The total reference mass available for an opposite pair of parameters. -/
def supply (ν : Measure Circle) (m : ℕ) (γ : ℝ) (a : ℂ) :=
  ∫ x, weight (n := m + 1) ν γ (pool m a (-a)) (pool m a (-a)) x ∂Measure.pi (fun _ => ν)

variable [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)

theorem weight_pool_integrable (m : ℕ) (ha : ‖a‖ < 1) (hγ : 0 ≤ γ) (hg : γ ≤ 1) :
    Integrable (weight (n := m + 1) ν γ (pool m a (-a)) (pool m a (-a)))
      (Measure.pi fun _ => ν) := by
  have hb : ‖-a‖ < 1 := by rwa [norm_neg]
  have hp := profile_continuous ν (pool_continuous m ha hb) (fun z => (pool_pos m ha hb z).le)
  exact weight_integrable _ hγ hg hp hp.meas hp.nn hp.mass

include hν

theorem select_above_core (m : ℕ) (ha : ‖a‖ < 1) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    {u : ℝ} (hu : 0 ≤ u)
    (hd : (∫ x, coreSum m ha γ x ∂Measure.pi (fun _ => ν)) + u ≤ supply ν m γ a) :
    ∃ W : (Fin (m + 1) → Circle) → ℝ, Measurable W ∧ (∀ x, 0 ≤ W x) ∧
      Integrable W (Measure.pi fun _ => ν) ∧ coreSum m ha γ ≤ᵐ[Measure.pi (fun _ => ν)] W ∧
      W ≤ᵐ[Measure.pi (fun _ => ν)] weight ν γ (pool m a (-a)) (pool m a (-a)) ∧
      (∫ x, W x ∂Measure.pi (fun _ => ν)) =
        (∫ x, coreSum m ha γ x ∂Measure.pi (fun _ => ν)) + u := by
  have hb : ‖-a‖ < 1 := by rwa [norm_neg]
  have hp := (pool_continuous m ha hb).measurable
  exact select_surplus (coreSum_measurable m ha hγ) (coreSum_nonneg m ha γ)
    (coreSum_integrable m ha hγ) (weight_measurable _ hγ hp hp)
    (weight_nonneg ν γ _ fun z => (pool_pos m ha hb z).le)
    (weight_pool_integrable m ha hγ hg) (coreSum_weight hν m ha hγ hg) hu hd

end Thermal.Stability.Rate
