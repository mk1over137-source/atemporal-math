/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
-/
import Thermal.AllTemperatures
import Thermal.ExtendedLine

/-!
# The all-temperature bound for arbitrary joint densities on the line

The right side permits positive infinity. The negative parts are finite by
`Extended.line_negative`. The parameter β is the inverse temperature.
-/

open MeasureTheory Real

noncomputable section

namespace Thermal

/-- The logarithmic Lieb–Oxford free energy inequality on the line. -/
theorem line_free_energy {n : ℕ} {β : ℝ} (hβ : 0 < β) (hn : 0 < n)
    {ρ : ℝ → ℝ} {P : (Fin n → ℝ) → ℝ}
    (hP : Measurable P) (hp : ∀ x, 0 ≤ P x) (h1 : ∫ x, P x ∂Measure.pi (fun _ => volume) = 1)
    (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (hm : HasSummedMarginal (Measure.pi fun _ : Fin n => volume) volume P ρ)
    (hmom : Integrable fun x => ρ x * log (1 + |x|))
    (hent : Integrable fun x => ρ x * log⁺ (ρ x)) :
    let μ := Measure.pi fun _ : Fin n => (volume : Measure ℝ)
    (((β / 2) * (∫ x, ∫ y, ρ x * ρ y * -log |x - y|) +
      (1 - β / 2) * (∫ x, ρ x * log (ρ x)) - Cayley.cost n (β / 2) : ℝ) : EReal) ≤
      (β : EReal) * Extended.integral μ (fun x => P x * pairSum x) +
        Extended.integral μ (fun x => P x * log (P x)) := by
  have hg := half_pos hβ
  have h := Extended.line hg hP hp h1 hρ h0 hm hmom
    (line_bound hg hn hP hp h1 hρ h0 hm hmom hent)
  simpa only [show 2 * (β / 2) = β by ring] using h

end Thermal
