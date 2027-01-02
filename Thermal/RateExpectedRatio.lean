/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateExpectedLog

@[expose] public section

/-!
# A zero mean at every fixed singleton position

The singular logarithm and both denominator logarithms cancel under
the second Poisson law, before taking the first expectation.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open scoped ComplexConjugate

variable {a b : ℂ} {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ}

theorem mean_log_cross (hν : ν.real Set.univ = 2 * π) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (z : Circle) : (∫ w, log (crossFactor a b z w) ∂law ν (poissonP b)) = 0 := by
  let μ := law ν (poissonP b)
  let _ := poissonP_probability ν hν hb
  let _ := Weighted.haar_nullSingleton ν
  have : NullSingletonClass μ := by unfold μ law; infer_instance
  have hi := poisson_chord_int (ν := ν) hb z
  have hj := (log_denom_continuous ha).integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  have he : (fun w => log (crossFactor a b z w)) =ᵐ[μ]
      fun w => log ‖1 - a * conj b‖ + log (dist z w) -
        (log ‖1 - b * (z : ℂ)‖ + log ‖1 - a * (w : ℂ)‖) :=
    (μ.ae_ne z).mono fun _ h => crossFactor_log ha hb h.symm
  have hu : Integrable (fun w => log ‖1 - a * conj b‖ + log (dist z w)) μ :=
    (integrable_const _).add hi
  have hv : Integrable (fun w : Circle => log ‖1 - b * (z : ℂ)‖ + log ‖1 - a * (w : ℂ)‖) μ :=
    (integrable_const _).add hj
  rw [integral_congr_ae he, integral_sub hu hv, integral_add (integrable_const _) hi,
    integral_add (integrable_const _) hj]
  unfold μ
  rw [poisson_chord_mean hν hb,
    poisson_denom_mean hν ha hb, integral_const, integral_const]
  simp [add_comm]

theorem coord_cross_int (i j : Fin (m + 1)) (hne : i ≠ j)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    Integrable (fun x => log (crossFactor a b (x i) (x j))) (Measure.pi fun _ => ν) := by
  let μ := Measure.pi fun _ : Fin (m + 1) => ν
  let _ := Weighted.haar_nullSingleton ν
  have h₁ := (integrable_const (μ := μ) (log ‖1 - a * conj b‖)).add
    (coordinate_log_int ν i j hne)
  have he (k : Fin (m + 1)) : Continuous (fun x : Fin (m + 1) → Circle => x k) :=
    continuous_apply k
  have hc := ((log_denom_continuous hb).comp (he i)).add ((log_denom_continuous ha).comp (he j))
  refine (h₁.sub (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).congr ?_
  filter_upwards [distinct_ae (n := m + 1) ν] with x hx
  exact (crossFactor_log ha hb (hx.ne hne)).symm

end Thermal.Stability.Rate
