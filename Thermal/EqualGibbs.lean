/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.EqualGibbsGap

@[expose] public section

/-!
# Joint equality as a Gibbs identity plus equality of the concrete smooth flow
-/

open MeasureTheory Real Set Filter Topology

noncomputable section

namespace Thermal

variable {n : ℕ} {γ : ℝ}

open Poisson

/-- For every admissible marginal, equality requires both the sharp
smooth partition normalization and the normalized Gibbs density. -/
theorem circle_eq_iff_gap (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hn : 0 < n)
    {ρ : Circle → ℝ} {P : (Fin n → Circle) → ℝ}
    (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (hP : Measurable P) (hp : ∀ x, 0 ≤ P x)
    (hm : HasSummedMarginal (Measure.pi fun _ : Fin n => ν) ν P ρ)
    (h1 : ∫ x, P x ∂Measure.pi (fun _ : Fin n => ν) = 1)
    (hE : Integrable (fun x => P x * log (P x)) (Measure.pi fun _ : Fin n => ν))
    (hH : Integrable (fun x => P x * pairSum x) (Measure.pi fun _ : Fin n => ν))
    (hS : Integrable (fun y => ρ y * log (ρ y)) ν) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    let W := gibbsWeight γ (chordProduct (n := n)) ρ (circlePotential ν ρ)
    γ * (∫ y, ρ y * circlePotential ν ρ y ∂ν) + (1 - γ) * (∫ y, ρ y * log (ρ y) ∂ν) -
      dysonCost n γ = 2 * γ * (∫ x, P x * pairSum x ∂μ) + ∫ x, P x * log (P x) ∂μ ↔
      ZeroGap ν n γ (circleModes ν ρ) ∧
      P =ᵐ[μ] fun x => W x / ∫ y, W y ∂μ := by
  obtain ⟨hz, he⟩ := circle_dual_data ν hν hγ hγ' hn hρ h0 hP hp hm h1 hE hH hS
  exact he.trans (and_congr_left' (dual_iff_gap ν hν hγ hγ' hn hρ h0
    (intensity hρ h0 hp hm h1) hS hz.ne'))

/-- The equivalent condition in terms of zero dissipation at each positive time. -/
theorem circle_eq_iff_rate (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hn : 0 < n)
    {ρ : Circle → ℝ} {P : (Fin n → Circle) → ℝ}
    (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (hP : Measurable P) (hp : ∀ x, 0 ≤ P x)
    (hm : HasSummedMarginal (Measure.pi fun _ : Fin n => ν) ν P ρ)
    (h1 : ∫ x, P x ∂Measure.pi (fun _ : Fin n => ν) = 1)
    (hE : Integrable (fun x => P x * log (P x)) (Measure.pi fun _ : Fin n => ν))
    (hH : Integrable (fun x => P x * pairSum x) (Measure.pi fun _ : Fin n => ν))
    (hS : Integrable (fun y => ρ y * log (ρ y)) ν) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    let W := gibbsWeight γ (chordProduct (n := n)) ρ (circlePotential ν ρ)
    γ * (∫ y, ρ y * circlePotential ν ρ y ∂ν) + (1 - γ) * (∫ y, ρ y * log (ρ y) ∂ν) -
      dysonCost n γ = 2 * γ * (∫ x, P x * pairSum x ∂μ) + ∫ x, P x * log (P x) ∂μ ↔
      ZeroRate ν n γ (circleModes ν ρ) ∧
      P =ᵐ[μ] fun x => W x / ∫ y, W y ∂μ := by
  have hm' := intensity hρ h0 hp hm h1
  have hi := Integrable.of_integral_ne_zero (hm'.trans_ne (Nat.cast_ne_zero.mpr hn.ne'))
  have he := circle_eq_iff_gap ν hν hγ hγ' hn hρ h0 hP hp hm h1 hE hH hS
  exact he.trans (and_congr_left' (zeroGap_iff_zeroRate ν hν hγ.le hγ' (finite hi h0 hS)
    (fun _ => p_positive ν h0 hn hm')))

end Thermal
