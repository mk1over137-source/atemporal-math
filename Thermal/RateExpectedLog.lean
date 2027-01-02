/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RatePairIntegral

@[expose] public section

/-!
# Logarithmic means of a Poisson probability

The pole parameter and the centre of the corresponding probability
are complex conjugates. This fixes which denominator is averaged.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open scoped ComplexConjugate

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
  {a b : ℂ} {ν : Measure Circle}

/-- Integrability under a density with no sign ambiguity. -/
theorem integrable_law (hm : Measurable f) (hp : ∀ x, 0 ≤ f x) :
    Integrable g (law μ f) ↔ Integrable (fun x => f x * g x) μ := by
  rw [law, integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _), smul_eq_mul]

theorem pool_zero (a b : ℂ) : pool 0 a b = poissonP a := by
  funext z
  simp [pool, poissonP, div_eq_inv_mul]

theorem log_denom_continuous (ha : ‖a‖ < 1) :
    Continuous (fun z : Circle => log ‖1 - a * (z : ℂ)‖) :=
  Continuous.log (by fun_prop) fun z => (pole_denom ha z).ne'

variable [ν.IsHaarMeasure] (hν : ν.real Set.univ = 2 * π)

theorem poisson_chord_int (hb : ‖b‖ < 1) (z : Circle) :
    Integrable (fun w => log (dist z w)) (law ν (poissonP b)) :=
  (integrable_law (poissonP_continuous hb).measurable
    (fun w => (poissonP_pos hb w).le)).mpr (compact_mul_int (poissonP_continuous hb) (log_dist_int ν z))

include hν

theorem poisson_chord_mean (hb : ‖b‖ < 1) (z : Circle) :
    (∫ w, log (dist z w) ∂law ν (poissonP b)) = log ‖1 - b * (z : ℂ)‖ := by
  have he := pool_potential hν 0 hb hb z
  rw [pool_zero, circlePotential, Nat.cast_zero, zero_mul, sub_zero] at he
  simp_rw [mul_neg, integral_neg] at he
  rw [integral_law ν (poissonP_continuous hb).measurable (fun w => (poissonP_pos hb w).le)]
  exact neg_injective he

theorem poisson_denom_mean (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    (∫ w, log ‖1 - a * (w : ℂ)‖ ∂law ν (poissonP b)) = log ‖1 - a * conj b‖ := by
  have he := pool_log hν 0 hb hb ha
  rw [pool_zero, Nat.cast_zero, zero_mul, add_zero] at he
  rw [integral_law ν (poissonP_continuous hb).measurable (fun w => (poissonP_pos hb w).le)]
  exact he

end Thermal.Stability.Rate
