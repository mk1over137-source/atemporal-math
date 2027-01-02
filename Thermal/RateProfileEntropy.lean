/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateDensityLaw

@[expose] public section

/-!
# From a fitted conditional to the error in the exceptional integral

No boundedness or entropy control on the discarded conditional is
required for the truncation. Its unnormalized mass suffices.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {m : ℕ} {ν : Measure Circle} [ν.IsHaarMeasure]
  {P : (Fin (m + 1) → Circle) → ℝ} {ρ u : Circle → ℝ}

/-- Insert the two fitted parameters and work with any representative of
the conditional intensity. -/
theorem conditional_excess (hν : ν.real Set.univ = 2 * π)
    (d : CircleData ν P ρ) {E : Set (Fin (m + 1) → Circle)} (hm : MeasurableSet E) {p : ℝ}
    (he : (∫ x in E, P x ∂Measure.pi (fun _ => ν)) = p) (hp : 0 < p) (hq : p < 1)
    (du : CircleData ν (fun x => (1 - p)⁻¹ * Eᶜ.indicator P x) u)
    {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    ∃ e : Circle → ℝ, (∀ z, 0 ≤ e z) ∧ Integrable e ν ∧
      (∫ z, e z ∂ν) = relative ν u (pool m a b) + ((m + 1 : ℕ) : ℝ) * p ∧
      ∀ᵐ z ∂ν, ρ z ≤ exp 2 * pool m a b z + e z := by
  have hn := Nat.succ_pos m
  have hc := pool_continuous m ha hb
  have hs := pool_pos m ha hb
  have hi := profile_continuous ν hc (fun z => (hs z).le)
  exact profile_excess (profile_of_law hn du) (d.density_integrable hn) hc hs hi.mass
    du.mass_eq d.mass_eq (by simpa using pool_mass hν m ha hb)
    hp.le (conditional_le hn d hm he hp hq du)

end Thermal.Stability.Rate
