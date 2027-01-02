/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.CayleyTransfer
public import Thermal.Weighted

@[expose] public section

/-!
# Free energy on the line from the circular flow

The analytic model is required at min(γ,1), where twice γ is the inverse
temperature. Above one the earlier static inequality gives the other branch.
-/

open MeasureTheory Real

noncomputable section

namespace Thermal.Cayley

variable {n : ℕ} {P : (Fin n → ℝ) → ℝ} {ρ : ℝ → ℝ} {γ : ℝ}

/-- The constant of the two regimes, with inverse temperature equal to twice γ. -/
def cost (n : ℕ) (γ : ℝ) : ℝ :=
  if γ ≤ 1 then dysonCost n γ else γ * n * log (2 * π) + log (n.factorial)

/-- The finite line inequality follows from the circle case at the clipped exponent. -/
theorem LineData.all_temperatures (h : LineData P ρ)
    (hc : let μ := Measure.pi fun _ : Fin n => angle
      let b := min γ 1
      b * (∫ z, density ρ z * circlePotential angle (density ρ) z ∂angle) +
          (1 - b) * (∫ z, density ρ z * log (density ρ z) ∂angle) - dysonCost n b ≤
        2 * b * (∫ z, joint P z * pairSum z ∂μ) + ∫ z, joint P z * log (joint P z) ∂μ) :
    let μ := Measure.pi fun _ : Fin n => (volume : Measure ℝ)
    γ * (∫ x, ∫ y, ρ x * ρ y * -log |x - y|) + (1 - γ) * (∫ x, ρ x * log (ρ x)) -
      cost n γ ≤ 2 * γ * (∫ x, P x * pairSum x ∂μ) + ∫ x, P x * log (P x) ∂μ := by
  have hl := h.line_of_circle (γ := min γ 1) (C := dysonCost n (min γ 1)) hc
  unfold cost
  by_cases hg : γ ≤ 1
  · rw [ite_eq_left hg]
    rwa [min_eq_left hg] at hl
  · rw [ite_eq_right hg]
    have hg' := (lt_of_not_ge hg).le
    rw [min_eq_right hg'] at hl
    simp only [one_mul, sub_self, zero_mul, add_zero, mul_one] at hl
    dsimp only
    rw [mul_comm (2 : ℝ) γ, mul_assoc γ 2]
    exact above_two hg' h.static.2.2 hl

/-- Earlier reduction for a supplied circular model at the clipped exponent.
For the unconditional statement see Thermal.line_free_energy in Thermal.FullLine. -/
theorem line_of_model {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ω : Measure Circle} {L : ℝ}
    (a : Evolution n (min γ 1) Circle (circleModes angle (density ρ)))
    (model : a.Model E F ω)
    (bd : BoundaryInputs angle a.ref (min γ 1) chordProduct (density ρ)
      (circlePotential angle (density ρ)) a.V a.p (angleCost n (min γ 1)))
    (hl : ∀ s, 0 < s → ∀ x, L ≤ a.V s x)
    (hex : ∀ s, 0 < s → ∀ x, a.V s x =
      ∑' k : ℕ, (abelMode (circleModes angle (density ρ)) s k * (x : ℂ) ^ (k + 1)).re)
    (hγ : 0 < γ) (hn : 0 < n)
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
  have h : LineData P ρ := ⟨hn, hP, hp, h1, hρ, h0, hm, hmom, hent, hE, hH⟩
  have hν : NullSingletonClass angle := Weighted.haar_nullSingleton angle
  obtain ⟨hJ', hH', hS', -⟩ := h.transfer γ
  exact h.all_temperatures (circle_of_model a model bd (lt_min hγ one_pos) hn hl hex
    (measurable_joint hP) (joint_nonneg hp) (marginal hP hρ hm) h.joint_mass hJ' hH' hS')

end Thermal.Cayley
