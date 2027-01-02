/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEventMoment

@[expose] public section

/-!
# The axis cost from two known profiles
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} {f g ρ u : Circle → ℝ}

theorem axis_comparison (hr : Integrable ρ ν) (df : Integrable f ν) (dg : Integrable g ν)
    (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, 0 ≤ g z) :
    axisMoment ν ρ ≤ 4 * (∫ z, |ρ z - (f z + g z)| ∂ν) +
      (chordMoment ν 1 f + chordMoment ν (-1) g) := by
  have hi := (hr.sub (df.add dg)).abs
  have h₁ := chordMoment_int 1 df
  have h₂ := chordMoment_int (-1) dg
  have h := integral_mono (axisCost_int hr) ((hi.const_mul 4).add (h₁.add h₂))
    (fun z => axis_pointwise z _ (hf z) (hg z))
  rw [integral_add' (hi.const_mul 4) (h₁.add h₂), integral_const_mul,
    integral_add' h₁ h₂] at h
  exact h
end Thermal.Stability.Rate
