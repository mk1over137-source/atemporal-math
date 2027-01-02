/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateFrameScalar

@[expose] public section

/-!
# Contraction under the first moment
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} {u : Circle → ℝ}

theorem Profile.first_int (h : Profile ν u) :
    Integrable (fun z => u z • (z : ℂ)) ν := by
  have hm : Measurable (fun z : Circle => u z • (z : ℂ)) := h.meas.smul (by fun_prop)
  refine h.mass.mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [norm_smul, Real.norm_of_nonneg (h.nn z), Circle.norm_coe, mul_one]

theorem first_diff {v : Circle → ℝ} (hu : Profile ν u) (hv : Profile ν v) :
    ‖(∫ z, u z • (z : ℂ) ∂ν) - (∫ z, v z • (z : ℂ) ∂ν)‖ ≤
      ∫ z, |u z - v z| ∂ν := by
  rw [← integral_sub hu.first_int hv.first_int]
  have h := norm_integral_le_integral_norm
    (fun z : Circle => u z • (z : ℂ) - v z • (z : ℂ)) (μ := ν)
  simpa only [← sub_smul, norm_smul, Real.norm_eq_abs, Circle.norm_coe, mul_one] using h
end Thermal.Stability.Rate
