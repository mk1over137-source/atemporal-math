/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
-/
import LogGas.SharpLine

/-!
# One-particle data for disjoint products
-/

open MeasureTheory Real Filter Set
open scoped ENNReal Topology

noncomputable section

namespace Thermal.Packet

/-- Relative to Lebesgue measure throughout. -/
def entropy (f : ℝ → ℝ) := ∫ x, f x * log (f x)

/-- The two-density logarithmic interaction integrand on the product space. -/
def cross (f g : ℝ → ℝ) (z : ℝ × ℝ) := f z.1 * g z.2 * -log |z.1 - z.2|

/-- Interaction of the two densities, with no factor of one half. -/
def energy (f g : ℝ → ℝ) := ∫ z, cross f g z

/-- Data on each component. -/
structure UnitLaw (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  pos : ∀ x, 0 ≤ f x
  mass : ∫ x, f x = 1
  ent : Integrable (fun x => f x * log (f x))
  diag : Integrable (cross f f)
  compact : HasCompactSupport f

theorem UnitLaw.int {f : ℝ → ℝ} (h : UnitLaw f) : Integrable f :=
  Integrable.of_integral_ne_zero (h.mass.trans_ne one_ne_zero)

end Thermal.Packet
