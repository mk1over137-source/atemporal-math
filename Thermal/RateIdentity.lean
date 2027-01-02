/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSignedMain

@[expose] public section

/-!
# The tail written with the relative entropy integral
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

/-- The entropy cutoff is inclusive, the deficit cutoff strict.
The tail need not attain its supremum. -/
theorem threshold_rate {ν : Measure Circle} [ν.IsHaarMeasure] {n : ℕ} {γ : ℝ}
    (hν : ν.real Set.univ = 2 * π) (hn : 2 ≤ n) (hγ : 0 < γ) (hg : γ < 1) :
    let S := fun t : ℝ => {g : ℝ | ∃ (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ),
      CircleData ν P ρ ∧ (∫ z, ρ z • (z : ℂ) ∂ν) = 0 ∧
      t ≤ (∫ x, P x * log (P x / Sharp.P n γ x) ∂configBase ν n) ∧
      deficit ν γ P ρ < threshold n γ ∧ g = threshold n γ - deficit ν γ P ρ}
    let a := fun t : ℝ => if γ < 1 / 2 then exp (-γ * t)
      else if γ = 1 / 2 then (1 + t) * exp (-t / 2) else exp (-t / 2)
    ∃ c C T : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, T ≤ t →
      (S t).Nonempty ∧ BddAbove (S t) ∧ c * a t ≤ sSup (S t) ∧ sSup (S t) ≤ C * a t := by
  intro S a
  have he (t : ℝ) : S t = gaps ν n γ t := by
    ext g
    constructor
    · rintro ⟨P, ρ, d, hz, hk, hf, rfl⟩
      have h := (joint_eq_integral ν γ d.h1 d.hE d.hH).2
      exact ⟨P, ρ, ⟨d, hz⟩, hk.trans_eq h.symm, sub_pos.mpr hf, rfl⟩
    rintro ⟨P, ρ, ⟨d, hz⟩, hk, hf, rfl⟩
    have h := (joint_eq_integral ν γ d.h1 d.hE d.hH).2
    exact ⟨P, ρ, d, hz, hk.trans_eq h, sub_pos.mp hf, rfl⟩
  obtain ⟨c, C, T, hc, hC, hu⟩ := endpoint_proved ν hν n γ hn hγ hg
  refine ⟨c, C, T, hc, hC, ?_⟩
  intro t ht
  rw [he t]
  exact hu t ht
end Thermal.Stability.Rate
