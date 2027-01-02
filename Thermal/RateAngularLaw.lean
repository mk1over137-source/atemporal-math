/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateAngularIntegral

@[expose] public section

/-!
# Rotations as changes of frame
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open scoped ComplexConjugate

theorem frameAction.rotate_ne (q : Circle) (hn : (q : ℂ) ≠ -1) :
    frameAction (fun z => q * z) := by
  obtain ⟨u, v, hu, hv, he⟩ := phase_parameters (Circle.norm_coe q) hn
  let w := pole (-u) v
  have hw : ‖w‖ < 1 := pole_inside (by rwa [norm_neg]) hv
  have h : ‖-w‖ < 1 := by rwa [norm_neg]
  have e : (fun z => q * z) = centerShift hv ∘ centerShift hu ∘ centerShift h := by
    funext z
    apply Circle.ext
    simp only [Function.comp_apply, Circle.coe_mul, centerShift_comp hu hv, he]
    rw [← centerShift_coe hw, centerShift_left hw z]
  rw [e]
  exact (frameAction.center hv).comp ((frameAction.center hu).comp (frameAction.center h))

theorem frameAction.rotate (q : Circle) : frameAction (fun z => q * z) := by
  by_cases hn : (q : ℂ) = -1
  · let j : Circle := ⟨Complex.I, by
      change Complex.I ∈ Metric.sphere (0 : ℂ) 1
      rw [Metric.mem_sphere, dist_zero_right, Complex.norm_I]⟩
    have hj : (j : ℂ) ≠ -1 := by
      intro h
      have hi := congrArg Complex.im h
      change Complex.I.im = (-1 : ℂ).im at hi
      norm_num at hi
    have e : j * j = q := by
      apply Circle.ext
      rw [Circle.coe_mul, hn]
      exact Complex.I_mul_I
    have h := frameAction.rotate_ne j hj
    rw [← e]
    simpa only [Function.comp_def, mul_assoc] using h.comp h
  exact frameAction.rotate_ne q hn
end Thermal.Stability.Rate
