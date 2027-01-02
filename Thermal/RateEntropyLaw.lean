/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEntropyMain

@[expose] public section

/-!
# Rate in terms of one finite log ratio
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

/-- The same rate with a single integrability test. The measurable summed
marginal and its zero first moment are still required. -/
theorem threshold_rate_single_test {ν : Measure Circle} [ν.IsHaarMeasure] {n : ℕ} {γ : ℝ}
    (hν : ν.real Set.univ = 2 * π) (hn : 2 ≤ n) (hγ : 0 < γ) (hg : γ < 1) :
    let ok := fun (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ) =>
      Measurable P ∧ (∀ x, 0 ≤ P x) ∧ (∫ x, P x ∂configBase ν n) = 1 ∧
      Measurable ρ ∧ (∀ z, 0 ≤ ρ z) ∧ HasSummedMarginal (configBase ν n) ν P ρ ∧
      Integrable (fun x => P x * log (P x / Sharp.P n γ x)) (configBase ν n)
    let S := fun t : ℝ => {g : ℝ | ∃ (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ),
      ok P ρ ∧ (∫ z, ρ z • (z : ℂ) ∂ν) = 0 ∧
      t ≤ (∫ x, P x * log (P x / Sharp.P n γ x) ∂configBase ν n) ∧
      deficit ν γ P ρ < threshold n γ ∧ g = threshold n γ - deficit ν γ P ρ}
    let a := fun t : ℝ => if γ < 1 / 2 then exp (-γ * t)
      else if γ = 1 / 2 then (1 + t) * exp (-t / 2) else exp (-t / 2)
    ∃ c C T : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, T ≤ t →
      (S t).Nonempty ∧ BddAbove (S t) ∧ c * a t ≤ sSup (S t) ∧ sSup (S t) ≤ C * a t := by
  intro ok S a
  have hl (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ) : ok P ρ ↔ CircleData ν P ρ := by
    constructor
    · rintro ⟨hP, hp, h1, hr, h0, hm, hk⟩
      exact (data_iff_ratio (by omega) hγ.le hr h0 hm hP hp h1).mpr hk
    intro d
    exact ⟨d.hP, d.hp, d.h1, d.hρ, d.h0, d.hm,
      (joint_eq_integral ν γ d.h1 d.hE d.hH).1⟩
  simp only [S, hl]
  exact threshold_rate hν hn hγ hg

end Thermal.Stability.Rate
