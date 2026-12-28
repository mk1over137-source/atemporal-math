/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
-/
import Thermal.EqualIdentify
import Thermal.EqualDiskTilt
import Thermal.EqualMany

/-!
# Classification at and below inverse temperature two
-/

open MeasureTheory MvPolynomial Filter
open scoped ComplexConjugate Topology

noncomputable section

namespace Thermal

variable {n : ℕ}

open Mobius Poisson Real Set

variable {γ : ℝ}

private theorem gap_of_profiles (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (hγ : 0 < γ) (hg : γ ≤ 1) (hn : 0 < n) {ρ : Circle → ℝ}
    (h : Profiles ν n γ ρ) : ZeroGap ν n γ (circleModes ν ρ) := by
  obtain ⟨a, ha, he, hs⟩ := h
  have hm := profile_modes hν ha hs
  rcases hg.eq_or_lt with rfl | hlt
  · exact many_gap ν hν hn ha hm
  let i : Fin n := ⟨0, hn⟩
  refine one_gap ν hν hn hγ.le (ha i) ?_
  intro k
  rw [hm]
  simp [fun j => he hlt j i]

/-- Both implications for the full finite branch up to the transition. -/
theorem circle_shapes (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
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
      Profiles ν n γ ρ ∧
      P =ᵐ[μ] fun x => W x / ∫ y, W y ∂μ := by
  refine Iff.trans (circle_eq_iff_gap ν hν hγ hγ' hn hρ h0 hP hp hm h1 hE hH hS) ?_
  exact and_congr_left' ⟨of_gap hν hγ hγ' hn hρ h0 (intensity hρ h0 hp hm h1) hS,
    gap_of_profiles ν hν hγ hγ' hn⟩

end Thermal
