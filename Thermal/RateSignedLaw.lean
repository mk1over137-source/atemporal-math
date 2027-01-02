/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSignedEstimate

@[expose] public section

/-!
# Discrepancy of an event intensity from the full intensity
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {n : ℕ}
  {P : (Fin n → Circle) → ℝ} {ρ : Circle → ℝ} {γ p : ℝ}
  {E : Set (Fin n → Circle)}

theorem event_mode_budget (hν : ν.real Set.univ = 2 * π) (hn : 0 < n)
    (hγ : 0 < γ) (hg : γ < 1) (d : CircleData ν P ρ) (hm : MeasurableSet E)
    (he : (∫ x in E, P x ∂configBase ν n) = p) (hp : 0 < p) (hq : p < 1) :
    ∃ v, CircleData ν (fun x => p⁻¹ * E.indicator P x) v ∧
      (∀ z, p * v z ≤ ρ z) ∧
      ∀ s : Finset ℕ, γ * p * ∑ k ∈ s, modeGap ν v ρ k ≤ deficit ν γ P ρ + log 2 := by
  obtain ⟨u, v, du, dv, hρ, ru, rv, eq⟩ := conditional_deficit γ hn d hm he hp hq
  have ht := sub_nonneg.mpr hq.le
  refine ⟨v, dv, ?_, ?_⟩
  · intro z
    rw [hρ, mix]
    exact le_add_of_nonneg_left (mul_nonneg ht (du.h0 z))
  intro s
  have i := d.density_integrable hn
  have hu := ru.nonneg (profile_of_law hn du) i (du.mass_eq.trans d.mass_eq.symm)
  have hv := rv.nonneg (profile_of_law hn dv) i (dv.mass_eq.trans d.mass_eq.symm)
  have hr := mul_nonneg (sub_nonneg.mpr hg.le)
    (add_nonneg (mul_nonneg ht hu) (mul_nonneg hp.le hv))
  have h := mixture_mode_budget hν hn d du dv hp.le hq.le hρ s
  linarith only [eq, hr, mul_nonneg ht (du.nonneg hν hγ hg hn),
    mul_nonneg hp.le (dv.nonneg hν hγ hg hn), mul_le_mul_of_nonneg_left h hγ.le,
    binEntropy_le_log_two (p := p)]
end Thermal.Stability.Rate
