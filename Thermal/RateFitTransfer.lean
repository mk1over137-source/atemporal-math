/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateReturnIntegral

@[expose] public section

/-!
# Moving a two-component fit without changing the budget
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {a b u : ℂ} {H : ℝ}
    {w : Circle → ℝ}

theorem pairFit.move (fit : pairFit ν m w a b H)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hu : ‖u‖ < 1) :
    pairFit ν m (movedDensity hu w) (pole u a) (pole u b) H := by
  obtain ⟨f, g, df, dg, hf, hg, he, h⟩ := fit
  refine ⟨_, _, df.moved hu, dg.moved hu, (piece_shift hu df.meas df.mass).2.trans hf,
    (piece_shift hu dg.meas dg.mass).2.trans hg, ?_, ?_⟩
  · apply ae_of_shift hu
    filter_upwards [he] with z hz
    apply mul_left_cancel₀ (K_pos hu z).ne'
    rw [mul_add, pull_density, pull_density, pull_density, hz]
  have hi : movedDensity hu (poissonP a) = poissonP (pole u a) := by
    simpa only [one_mul] using poissonP_move hu ha 1
  have hj : Measurable (fun z => m * poissonP b z) :=
    measurable_const.mul (poissonP_continuous hb).measurable
  rwa [← hi, ← poissonP_move hu hb,
    relative_moved hu df.meas (poissonP_continuous ha).measurable,
    relative_moved hu dg.meas hj]
end Thermal.Stability.Rate
