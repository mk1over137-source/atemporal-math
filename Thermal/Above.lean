/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import LogGas.Line
public import Thermal.FreeEnergy

@[expose] public section

/-!
# The low-temperature branch from the threshold

The earlier LogGas library by Mohan Kolli with Claude supplies the static estimate.
Here J is the joint entropy. The bound at γ = 1 is a hypothesis in this module.
The interaction energy is written as the full ordered sum, equal to twice H.
-/

open MeasureTheory Set Real

namespace Thermal

/-- For γ ≥ 1, both contributions to the deficit have nonnegative coefficients. -/
theorem above_two {n : ℕ} {H₂ D S J γ : ℝ} (hg : 1 ≤ γ)
    (static : -S - n * log (2 * π) ≤ H₂ - D)
    (two : D - dysonCost n 1 ≤ H₂ + J) :
    γ * D + (1 - γ) * S - (γ * n * log (2 * π) + log (n.factorial)) ≤ γ * H₂ + J := by
  rw [dysonCost_one] at two
  linarith only [two, mul_le_mul_of_nonneg_left static (sub_nonneg.mpr hg)]

/-- Change of variables in the free-energy deficit. A is the integral of the
log Jacobian against the summed marginal. All four changes must be finite. -/
theorem change_of_variables {H₂ D S J H₂' D' S' J' A n : ℝ}
    (hH : H₂' = H₂ - (n - 1) * A) (hD : D' = D - n * A)
    (hS : S' = S - A) (hJ : J' = J - A) (γ : ℝ) :
    γ * H₂' + J' - (γ * D' + (1 - γ) * S') =
      γ * H₂ + J - (γ * D + (1 - γ) * S) := by
  rw [hH, hD, hS, hJ]
  ring

variable {n : ℕ} {ρ : ℝ → ℝ} {γ J : ℝ}

/-- Above the threshold on the line, the endpoint estimate alone suffices. -/
theorem above_two_line (hg : 1 ≤ γ) (hn : 0 < n) (hm : Measurable ρ)
    (h0 : ∀ x, 0 ≤ ρ x) (hmass : ∫ x, ρ x = n)
    (hmom : Integrable fun x => ρ x * log (1 + |x|)) (hent : Integrable fun x => ρ x * log⁺ (ρ x))
    (P : Measure (Fin n → ℝ)) [IsProbabilityMeasure P]
    (hP : ∑ i, P.map (fun x => x i) = volume.withDensity fun x => ENNReal.ofReal (ρ x))
    (hne : ∀ᵐ x ∂P, ∀ i j, i ≠ j → x i ≠ x j)
    (hint : Integrable (fun x => ∑ i, ∑ j ∈ Finset.univ.erase i, -log |x i - x j|) P) :
    let D := ∫ x, ∫ y, ρ x * ρ y * -log |x - y|
    let H₂ := ∫ x, ∑ i, ∑ j ∈ Finset.univ.erase i, -log |x i - x j| ∂P
    D - dysonCost n 1 ≤ H₂ + J →
    γ * D + (1 - γ) * (∫ x, ρ x * log (ρ x)) -
      (γ * n * log (2 * π) + log (n.factorial)) ≤ γ * H₂ + J :=
  above_two hg (LogGas.theoremL_line hn hm h0 hmass hmom hent P hP hne hint).2.2

/-- Above the threshold on the circle, the endpoint estimate alone suffices. -/
theorem above_two_circle (hg : 1 ≤ γ) (hn : 0 < n) (hm : Measurable ρ)
    (h0 : ∀ x, 0 ≤ ρ x) (hmass : ∫ x in (0 : ℝ)..2 * π, ρ x = n)
    (hent : IntegrableOn (fun x => ρ x * log⁺ (ρ x)) (Ioc 0 (2 * π)))
    (P : Measure (Fin n → ℝ)) [IsProbabilityMeasure P]
    (hP : ∑ i, P.map (fun x => x i) =
      (volume.restrict (Ioc 0 (2 * π))).withDensity fun x => ENNReal.ofReal (ρ x))
    (hne : ∀ᵐ x ∂P, ∀ i j, i ≠ j → x i ≠ x j)
    (hint : Integrable (fun x => ∑ i, ∑ j ∈ Finset.univ.erase i,
      -log |2 * sin ((x i - x j) / 2)|) P) :
    let D := ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π,
      ρ x * ρ y * -log |2 * sin ((x - y) / 2)|
    let H₂ := ∫ x, ∑ i, ∑ j ∈ Finset.univ.erase i, -log |2 * sin ((x i - x j) / 2)| ∂P
    D - dysonCost n 1 ≤ H₂ + J →
    γ * D + (1 - γ) * (∫ x in (0 : ℝ)..2 * π, ρ x * log (ρ x)) -
      (γ * n * log (2 * π) + log (n.factorial)) ≤ γ * H₂ + J :=
  above_two hg (LogGas.theoremL_circle hn hm h0 hmass hent P hP hne hint).2.2

end Thermal
