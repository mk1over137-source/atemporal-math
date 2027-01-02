/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateVariation

@[expose] public section

/-!
# The fitted estimate is independent of chosen marginal versions

A fixed joint density determines the intensity almost everywhere.
Transport the pointwise split to any given conditional intensity.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {n : ℕ} {ν : Measure Circle} [IsFiniteMeasure ν]
  {P : (Fin n → Circle) → ℝ} {ρ u : Circle → ℝ}

theorem same_intensity (d : CircleData ν P ρ) (d' : CircleData ν P u) : ρ =ᵐ[ν] u := by
  have hm : law ν ρ = law ν u := d.hm.symm.trans d'.hm
  have h := (withDensity_eq_iff_of_sigmaFinite d.hρ.ennreal_ofReal.aemeasurable
    d'.hρ.ennreal_ofReal.aemeasurable).mp hm
  exact h.mono fun z hz => (ENNReal.ofReal_eq_ofReal_iff (d.h0 z) (d'.h0 z)).mp hz

theorem conditional_le (hn : 0 < n) (d : CircleData ν P ρ)
    {E : Set (Fin n → Circle)} (hm : MeasurableSet E) {p : ℝ}
    (he : (∫ x in E, P x ∂Measure.pi (fun _ => ν)) = p) (hp : 0 < p) (hq : p < 1)
    (du : CircleData ν (fun x => (1 - p)⁻¹ * Eᶜ.indicator P x) u) :
    ∀ᵐ z ∂ν, (1 - p) * u z ≤ ρ z := by
  obtain ⟨w, v, hw, hv, -, hρ, -⟩ := conditional_laws hn d hm he hp hq
  filter_upwards [same_intensity du hw] with z hz
  rw [hz, hρ]
  exact le_add_of_nonneg_right (mul_nonneg hp.le (hv.h0 z))

end Thermal.Stability.Rate
