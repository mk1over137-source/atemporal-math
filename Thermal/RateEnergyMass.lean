/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEnergyIntegral

@[expose] public section

/-!
# Small local mass controls the singular energy
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Cutoff

variable {ν : Measure Circle} [ν.IsHaarMeasure] {ρ : Circle → ℝ}
  {n : ℕ} {P : (Fin n → Circle) → ℝ} {c r R γ : ℝ}

theorem spread_energy (hν : ν.real Set.univ = 2 * π) (hn : 0 < n) (hR : 0 < R) :
    ∃ T : ℝ, ∀ (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ),
      CircleData ν P ρ → (∀ x, localMass ν ρ R x ≤ 1 / 16) →
      pairing ν ρ ρ ≤ T + marginal ν n ρ / 2 := by
  let c := (n : ℝ) / (2 * π)
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨r, hr, hr', hs⟩ := spread_scale c (chordMass ν) hR
  obtain ⟨T, hT⟩ := trimmed_cap ν n hc hr
  refine ⟨T, ?_⟩
  intro P ρ d h
  have hi := d.density_integrable hn
  have hb (x) := (small_local_mass hi d.h0 hr' x).trans (h x)
  have hg : Integrable (fun x => phi c (ρ x)) ν ∧
      (∫ x, phi c (ρ x) ∂ν) = marginal ν n ρ := marginal_integral ν hν hn d.mass_eq d.hS
  have he := energy_bound d.hρ hi d.h0 d.hS hc hr hg.1 hb
  rw [hg.2] at he
  have hm := d.marginal_nonneg hν hn
  unfold pairing
  linarith only [(abs_le.mp he).2, (abs_le.mp (hT ρ hi d.h0 d.mass_eq)).2,
    mul_le_mul_of_nonneg_left hs hm]
end Thermal.Stability.Rate
