/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RatePotentialMap

@[expose] public section

/-!
# One additive constant in the potential of a signed difference

Expose the change of variables used internally in StabCenterEnergy.
The evaluation-point term drops out for two profiles of equal mass.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius

variable {ν : Measure Circle} [ν.IsHaarMeasure] {u v : Circle → ℝ} {a : ℂ}

theorem potential_moved (ha : ‖a‖ < 1) (hu : Measurable u) (hi : Integrable u ν) :
    ∀ᵐ x ∂ν, circlePotential ν (movedDensity ha u) (shift ha x) =
      circlePotential ν u x - (log (K a x) * (∫ y, u y ∂ν) + (∫ y, u y * log (K a y) ∂ν)) / 2 := by
  let := Weighted.haar_nullSingleton ν
  have hA := log_K_integrable ha hi
  filter_upwards [(Cutoff.potential_mean hu hi).2.2] with x hx
  have hm : Measurable (fun z => movedDensity ha u z * -log (dist (shift ha x) z)) :=
    (measurable_movedDensity ha hu).mul (by fun_prop)
  have hc : Integrable (fun y => (log (K a x) * u y + u y * log (K a y)) / 2) ν :=
    ((hi.const_mul _).add hA).div_const 2
  rw [circlePotential, (point_change ν ha).integral hm, circlePotential,
    ← integral_const_mul, ← integral_add (hi.const_mul _) hA, ← integral_div,
    ← integral_sub hx hc]
  refine integral_congr_ae ?_
  filter_upwards [ν.ae_ne x] with y hy
  rw [← mul_assoc, pull_density, log_chord ha hy.symm]
  ring

theorem signed_moved (ha : ‖a‖ < 1) (d : Profile ν u) (e : Profile ν v)
    (hm : (∫ y, u y ∂ν) = ∫ y, v y ∂ν) :
    ∃ k : ℝ, ∀ᵐ x ∂ν,
      circlePotential ν (movedDensity ha u) (shift ha x) -
        circlePotential ν (movedDensity ha v) (shift ha x) =
      circlePotential ν u x - circlePotential ν v x - k := by
  refine ⟨((∫ y, u y * log (K a y) ∂ν) - (∫ y, v y * log (K a y) ∂ν)) / 2, ?_⟩
  filter_upwards [potential_moved ha d.meas d.mass, potential_moved ha e.meas e.mass]
    with x hx hy
  rw [hx, hy, hm]
  ring

end Thermal.Stability.Rate
