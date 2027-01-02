/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateAngularIdentity

@[expose] public section

/-!
# Cancel the translation in a composition
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open scoped ComplexConjugate

variable {a b u v : ℂ}

theorem viaShifts.phase (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    let q := (1 + v * conj u) / (1 + u * conj v)
    viaShifts a b (q * a) (q * b) := by
  let w := pole (-u) v
  have hw : ‖w‖ < 1 := pole_inside (by rwa [norm_neg]) hv
  have hn : ‖-w‖ < 1 := by rwa [norm_neg]
  have h := (viaShifts.step a b hn).trans
    ((viaShifts.step _ _ hu).trans (viaShifts.step _ _ hv))
  rw [pole_comp hu hv (pole_inside hn ha), pole_comp hu hv (pole_inside hn hb),
    pole_inverse hw ha, pole_inverse hw hb] at h
  exact h
end Thermal.Stability.Rate
