/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
-/
import Thermal.InverseTransfer
import Thermal.AllTemperatures

/-!
# Circular inequality at every positive temperature
-/

open MeasureTheory Real Set

noncomputable section

namespace Thermal

open Cayley

private theorem angle_unique (ν : Measure Circle) [ν.IsHaarMeasure]
    (hν : ν.real univ = 2 * π) : ν = angle := by
  have h : angle.real univ = 2 * π := by
    rw [Measure.real, angle_mass, ENNReal.toReal_ofReal two_pi_pos.le]
  have he := Measure.isMulLeftInvariant_eq_smul ν angle
  rw [he, measureReal_nnreal_smul_apply, h] at hν
  have hc : ν.haarScalarFactor angle = 1 := by
    apply NNReal.coe_injective
    change (ν.haarScalarFactor angle : ℝ) = 1
    exact mul_right_cancel₀ two_pi_pos.ne' (hν.trans (one_mul _).symm)
  rw [he, hc, one_smul]

variable {n : ℕ} {γ : ℝ}

/-- The two-regime estimate on the circle. At exponent above one
we use inverse Cayley transfer to bring in the static line bound. -/
theorem circle_all (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (hγ : 0 < γ) (hn : 0 < n)
    {ρ : Circle → ℝ} {P : (Fin n → Circle) → ℝ}
    (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (hP : Measurable P) (hp : ∀ x, 0 ≤ P x)
    (hm : HasSummedMarginal (Measure.pi fun _ : Fin n => ν) ν P ρ)
    (h1 : ∫ x, P x ∂Measure.pi (fun _ : Fin n => ν) = 1)
    (hE : Integrable (fun x => P x * log (P x)) (Measure.pi fun _ : Fin n => ν))
    (hH : Integrable (fun x => P x * pairSum x) (Measure.pi fun _ : Fin n => ν))
    (hS : Integrable (fun y => ρ y * log (ρ y)) ν) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    γ * (∫ y, ρ y * circlePotential ν ρ y ∂ν) + (1 - γ) * (∫ y, ρ y * log (ρ y) ∂ν) -
      cost n γ ≤ 2 * γ * (∫ x, P x * pairSum x ∂μ) + ∫ x, P x * log (P x) ∂μ := by
  have he := angle_unique ν hν
  subst ν
  have h := inverse_data hn hρ h0 hP hp hm h1 hE hH hS
  have heq := inverse_transfer hP hρ h γ
  have hb := line_bound hγ hn h.law h.nonneg h.mass h.measurable h.positive
    h.marginal h.moment h.entropy h.finiteJ h.finiteH
  dsimp only at heq hb ⊢
  linarith only [heq, hb]

end Thermal
