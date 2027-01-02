/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSignedMass

@[expose] public section

/-!
# A conditional intensity stays close on every central cut
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Cutoff

variable {ν : Measure Circle} [ν.IsHaarMeasure] {n : ℕ} {γ c : ℝ}

theorem event_cut_mass (hν : ν.real Set.univ = 2 * π) (hn : 0 < n)
    (hγ : 0 < γ) (hg : γ < 1) (A : ℝ) (hc : 0 < c) :
    ∃ η : ℝ, 0 < η ∧ ∀ {P : (Fin n → Circle) → ℝ} {ρ : Circle → ℝ},
      CircleData ν P ρ → deficit ν γ P ρ ≤ A → axisMoment ν ρ < η →
      ∀ {E : Set (Fin n → Circle)} {p : ℝ}, MeasurableSet E →
      (∫ x in E, P x ∂configBase ν n) = p → c ≤ p → p < 1 →
      ∃ v, CircleData ν (fun x => p⁻¹ * E.indicator P x) v ∧
        ∀ t : ℝ, 3 / 4 ≤ t → t ≤ 5 / 4 →
          |localMass ν v t 1 - localMass ν ρ t 1| < 1 / 32 := by
  obtain ⟨η, hη, ht⟩ := close_cuts n (A + log 2) hγ hc
  refine ⟨min η (c * η), lt_min hη (mul_pos hc hη), ?_⟩
  intro P ρ d hf hm E p he hE hp hq
  have hp' := hc.trans_le hp
  obtain ⟨v, dv, hv, hs⟩ := event_mode_budget hν hn hγ hg d he hE hp' hq
  have hi := d.density_integrable hn
  have hj := dv.density_integrable hn
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hm
  have hμ : axisMoment ν v < η := by
    apply lt_of_mul_lt_mul_left _ hp'.le
    exact (axisMoment_domination hi hj hv).trans_lt
      (h₂.trans_le (mul_le_mul_of_nonneg_right hp hη.le))
  refine ⟨v, dv, ht hi d.h0 d.mass_eq hj dv.h0 dv.mass_eq h₁ hμ hp ?_⟩
  intro s
  exact (hs s).trans (add_le_add hf le_rfl)
end Thermal.Stability.Rate
