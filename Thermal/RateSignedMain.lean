/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSequenceShift

@[expose] public section

/-!
# The sharp two-sided threshold rate
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

/-- The comparison constants and starting value may depend on the fixed parameters. -/
theorem endpoint_proved : endpoint := by
  apply endpoint_of_axis
  intro ν _ hν m γ _ hγ hg
  exact reachesAxis_proved hν m hγ hg
end Thermal.Stability.Rate
