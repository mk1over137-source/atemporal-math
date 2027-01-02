/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.Cayley

@[expose] public section

/-!
# Choice of the Poisson parameter
-/

open MeasureTheory Real Set Filter Topology
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Mobius

/-- Poisson density with parameter conjugate to the center of the disk. -/
def K (a : ℂ) (z : Circle) := (1 - ‖a‖ ^ 2) / ‖1 - a * (z : ℂ)‖ ^ 2

end Thermal.Mobius
