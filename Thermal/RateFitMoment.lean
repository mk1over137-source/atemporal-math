/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateFitModel

@[expose] public section

/-!
# Centring and the mean log Jacobian

Integrate the linear comparison against the intensity. Only the
complex first moment is needed for this sign.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius

variable {a : ℂ} {ν : Measure Circle} {u : Circle → ℝ}

theorem linear_moment (d : Profile ν u) (a : ℂ)
    (hz : (∫ z, u z • (z : ℂ) ∂ν) = 0) :
    Integrable (fun z => u z * (a * (z : ℂ)).re) ν ∧
      (∫ z, u z * (a * (z : ℂ)).re ∂ν) = 0 := by
  have hi : Integrable (fun z => u z • (z : ℂ)) ν := by
    have hm : Measurable (fun z : Circle => u z • (z : ℂ)) := d.meas.smul (by fun_prop)
    refine d.mass.mono' hm.aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [norm_smul, Real.norm_of_nonneg (d.nn z), Circle.norm_coe, mul_one]
  have hi' := hi.const_mul a
  have he : (∫ z, (a * (u z • (z : ℂ))).re ∂ν) =
      (∫ z, a * (u z • (z : ℂ)) ∂ν).re := integral_re hi'
  rw [integral_const_mul, hz, mul_zero, Complex.zero_re] at he
  have hr : Integrable (fun z => (a * (u z • (z : ℂ))).re) ν := hi'.re
  simpa only [mul_smul_comm, Complex.smul_re, smul_eq_mul] using And.intro hr he

theorem mean_log_nonpos (d : Profile ν u) (hz : (∫ z, u z • (z : ℂ) ∂ν) = 0)
    (ha : ‖a‖ < 1) : (∫ z, u z * log (K a z) ∂ν) ≤ 0 := by
  obtain ⟨C, hC⟩ := kernel_linear ha
  obtain ⟨hi, he⟩ := linear_moment d a hz
  have h (z : Circle) : u z * log (K a z) ≤ C * (u z * (a * (z : ℂ)).re) := by
    rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hC z) (d.nn z)
  refine (integral_mono (log_K_integrable ha d.mass) (hi.const_mul C) h).trans_eq ?_
  rw [integral_const_mul, he, mul_zero]

end Thermal.Stability.Rate
