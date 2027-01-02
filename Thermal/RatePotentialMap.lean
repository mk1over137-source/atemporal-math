/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RatePotentialBound

@[expose] public section

/-!
# Moving profiles and relative entropies

The same Jacobian enters numerator and denominator. The ratio
identity also holds with Lean's division convention on zero sets.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius

variable {ν : Measure Circle} [ν.IsHaarMeasure] {u v : Circle → ℝ} {a : ℂ}

theorem Profile.moved (d : Profile ν u) (ha : ‖a‖ < 1) :
    Profile ν (movedDensity ha u) := by
  have hm := measurable_movedDensity ha d.meas
  exact ⟨hm, fun _ => div_nonneg (d.nn _) (K_pos ha _).le, (piece_shift ha d.meas d.mass).1,
    ((point_change ν ha).entropy hm (pull_density ha u) d.ent (log_K_integrable ha d.mass)).1⟩

theorem relative_moved (ha : ‖a‖ < 1) (hu : Measurable u) (hv : Measurable v) :
    relative ν (movedDensity ha u) (movedDensity ha v) = relative ν u v := by
  have hm := measurable_movedDensity ha hu
  have h : Measurable (fun x => movedDensity ha u x *
      log (movedDensity ha u x / movedDensity ha v x)) :=
    hm.mul (hm.div (measurable_movedDensity ha hv)).log
  unfold relative
  rw [(point_change ν ha).integral h]
  apply integral_congr_ae
  filter_upwards with z
  rw [← mul_assoc, pull_density]
  have he : movedDensity ha u (shift ha z) / movedDensity ha v (shift ha z) = u z / v z := by
    rw [← mul_div_mul_left _ _ (K_pos ha z).ne', pull_density, pull_density]
  rw [he]

theorem reference_move (ha : ‖a‖ < 1) (N : ℝ) :
    movedDensity ha (fun z => N * poissonP a z) = fun _ => N / (2 * π) := by
  funext z
  let w := shift (a := -a) (by rwa [norm_neg]) z
  change N * poissonP a w / K a w = N / (2 * π)
  rw [poissonP, ← mul_assoc, mul_div_cancel_right₀ _ (K_pos ha w).ne', div_eq_mul_inv]

end Thermal.Stability.Rate
