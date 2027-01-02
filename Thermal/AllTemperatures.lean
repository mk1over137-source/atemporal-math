/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.AngularEstimate
public import Thermal.OuterRate
public import Thermal.PotentialClosure
public import Thermal.PoissonSmooth

@[expose] public section

/-!
# The logarithmic free-energy inequality

The inverse temperature is `2 * γ`. The line theorem covers every positive
temperature. Its two joint integrability hypotheses specify the real-valued
branch. No symmetry or smoothness assumption is imposed on the densities.
-/

open MeasureTheory Real Set

noncomputable section

namespace Thermal

variable {n : ℕ} {γ : ℝ}

/-- Explicit signs for the derivative along the Poisson evolution. -/
theorem poisson_sign (ν : Measure Circle) [ν.IsHaarMeasure] (hγ : 0 < γ) (hg : γ ≤ 1)
    (hn : 0 < n) : Poisson.Sign ν n γ := by
  intro t ht s hs hp
  let B := Outer.factor hp ((Poisson.p_smooth ht n hs).of_le (by simp))
  obtain ⟨F, H, hG, he, hh⟩ := Angle.graph_field γ ht hs B
  refine Angle.rate_nonneg ν hγ.le ht hs hp ?_
    (Angle.score_estimate ν hγ hg hn ht hs B hG.exponential hh)
  intro x
  rw [Angle.ev_exp, he]
  exact Angle.norm_exp_field γ ht hs B x

/-- The finite circle bound on the entire Dyson branch, for Haar mass `2 * π`. -/
theorem circle_bound (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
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
    γ * (∫ y, ρ y * circlePotential ν ρ y ∂ν) + (1 - γ) * (∫ y, ρ y * log (ρ y) ∂ν) -
      dysonCost n γ ≤ 2 * γ * (∫ x, P x * pairSum x ∂μ) + ∫ x, P x * log (P x) ∂μ := by
  exact Poisson.circle_of_sign ν hν hγ.le hγ' hn (poisson_sign ν hγ hγ' hn)
    hρ h0 hP hp hm h1 hE hH hS

open Cayley

/-- The finite line bound at every inverse temperature for every positive particle count. -/
theorem line_bound (hγ : 0 < γ) (hn : 0 < n)
    {ρ : ℝ → ℝ} {P : (Fin n → ℝ) → ℝ}
    (hP : Measurable P) (hp : ∀ x, 0 ≤ P x) (h1 : ∫ x, P x ∂Measure.pi (fun _ => volume) = 1)
    (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (hm : HasSummedMarginal (Measure.pi fun _ : Fin n => volume) volume P ρ)
    (hmom : Integrable fun x => ρ x * log (1 + |x|))
    (hent : Integrable fun x => ρ x * log⁺ (ρ x))
    (hE : Integrable (fun x => P x * log (P x)) (Measure.pi fun _ => volume))
    (hH : Integrable (fun x => P x * pairSum x) (Measure.pi fun _ => volume)) :
    let μ := Measure.pi fun _ : Fin n => (volume : Measure ℝ)
    γ * (∫ x, ∫ y, ρ x * ρ y * -log |x - y|) + (1 - γ) * (∫ x, ρ x * log (ρ x)) -
      cost n γ ≤ 2 * γ * (∫ x, P x * pairSum x ∂μ) + ∫ x, P x * log (P x) ∂μ := by
  exact Poisson.line_of_sign hγ hn (poisson_sign angle (lt_min hγ one_pos) (min_le_right _ _) hn)
    hP hp h1 hρ h0 hm hmom hent hE hH

end Thermal
