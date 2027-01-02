/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RatePotentialMain

@[expose] public section

/-!
# Marginal entropy in a fitted disk frame

After the move the reference has constant density. This identifies
the relative integral with the archived marginal entropy exactly.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius

variable {n : ℕ} {ν : Measure Circle} {u v : Circle → ℝ} {a : ℂ}

theorem relative_uniform (hn : 0 < n) (d : Profile ν u) (hm : (∫ z, u z ∂ν) = n) :
    relative ν u (fun _ => n / (2 * π)) = marginal ν n u := by
  have hc : 0 < (n : ℝ) / (2 * π) := by positivity
  have h := reference_continuous continuous_const (fun _ => hc) d.mass
  rw [(relative_eq d.nn (ae_of_all _ h.support) d.ent h.cross).2,
    integral_mul_const, hm, marginal]

variable [ν.IsHaarMeasure]

theorem relative_fit (hn : 0 < n) (ha : ‖a‖ < 1) (d : Profile ν u)
    (hm : (∫ z, u z ∂ν) = n) :
    relative ν u (fun z => n * poissonP a z) = marginal ν n (movedDensity ha u) := by
  have hv : Continuous (fun z => n * poissonP a z) :=
    continuous_const.mul (poissonP_continuous ha)
  rw [← relative_moved ha d.meas hv.measurable, reference_move]
  exact relative_uniform hn (d.moved ha) ((piece_shift ha d.meas d.mass).2.trans hm)

theorem moved_distance (ν : Measure Circle) [ν.IsHaarMeasure]
    (ha : ‖a‖ < 1) (hu : Measurable u) (hv : Measurable v) :
    (∫ z, |movedDensity ha u z - movedDensity ha v z| ∂ν) = ∫ z, |u z - v z| ∂ν := by
  have h : Measurable (fun z => |movedDensity ha u z - movedDensity ha v z|) :=
    ((measurable_movedDensity ha hu).sub (measurable_movedDensity ha hv)).abs
  rw [(point_change ν ha).integral h]
  apply integral_congr_ae
  filter_upwards with x
  rw [← abs_of_pos (K_pos ha x), ← abs_mul, mul_sub, pull_density, pull_density]

end Thermal.Stability.Rate
