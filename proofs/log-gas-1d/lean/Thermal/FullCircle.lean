/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
-/
import Thermal.InverseAll
import Thermal.ExtendedCircle

/-!
# The all-temperature inequality for arbitrary joint densities on the circle

The joint entropy and interaction allow positive infinity. The negative
parts are integrable by `Extended.circle_negative`. Only the positive part
of the marginal entropy is assumed finite. Here β is inverse temperature.
-/

open MeasureTheory Real Set

noncomputable section

namespace Thermal

theorem entropy_of_posLog {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsFiniteMeasure ν] {ρ : X → ℝ} (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (hent : Integrable (fun x => ρ x * log⁺ (ρ x)) ν) :
    Integrable (fun x => ρ x * log (ρ x)) ν := by
  refine integrable_of_le_of_le (g₁ := fun _ => (-1 : ℝ))
    (g₂ := fun x => ρ x * log⁺ (ρ x)) (hρ.mul (measurable_log.comp hρ)).aestronglyMeasurable
    (ae_of_all _ fun x => ?_) (ae_of_all _ fun x => LogGas.mul_log_le_posLog (h0 x))
    (integrable_const _) hent
  exact le_trans (by linarith only [h0 x]) (self_sub_one_le_mul_log (h0 x))

/-- The logarithmic Lieb–Oxford free energy inequality on the circle. -/
theorem circle_free_energy (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    {n : ℕ} {β : ℝ} (hβ : 0 < β) (hn : 0 < n)
    {ρ : Circle → ℝ} {P : (Fin n → Circle) → ℝ}
    (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (hP : Measurable P) (hp : ∀ x, 0 ≤ P x)
    (hm : HasSummedMarginal (Measure.pi fun _ : Fin n => ν) ν P ρ)
    (h1 : ∫ x, P x ∂Measure.pi (fun _ : Fin n => ν) = 1)
    (hent : Integrable (fun x => ρ x * log⁺ (ρ x)) ν) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    (((β / 2) * (∫ y, ρ y * circlePotential ν ρ y ∂ν) +
      (1 - β / 2) * (∫ y, ρ y * log (ρ y) ∂ν) - Cayley.cost n (β / 2) : ℝ) : EReal) ≤
      (β : EReal) * Extended.integral μ (fun x => P x * pairSum x) +
        Extended.integral μ (fun x => P x * log (P x)) := by
  have hg := half_pos hβ
  have h := Extended.circle ν hg hP hp h1 (fun hE hH =>
    circle_all ν hν hg hn hρ h0 hP hp hm h1 hE hH (entropy_of_posLog hρ h0 hent))
  simpa only [show 2 * (β / 2) = β by ring] using h

end Thermal
