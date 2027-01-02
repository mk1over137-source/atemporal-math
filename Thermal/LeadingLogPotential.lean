/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTailLog

@[expose] public section

/-!
# The signed potential at vanishing entropy against a constant reference
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

open Mobius Cutoff

variable {ν : Measure Circle} [ν.IsHaarMeasure] {u : Circle → ℝ} {A c : ℝ}

/-- A bound uniform in the test point. -/
theorem potential_remainder (a : Profile ν u) (hc : 0 < c)
    (hm : (∫ z, u z ∂ν) = ∫ _ : Circle, c ∂ν) (hA : 2 ≤ A) :
    ∀ᵐ z ∂ν, |circlePotential ν u z - circlePotential ν (fun _ => c) z| ≤
      A * (∫ y, |u y - c| ∂ν) + 2 * relative ν u (fun _ => c) +
        2 * c * exp (-A / 2) * chordMass ν := by
  let f y := u y * log (u y / c)
  have hi : Integrable f ν := relative_integrable a continuous_const (fun _ => hc)
  have hj := (a.mass.sub' (integrable_const c)).abs
  have hk : Integrable (fun y => f y - u y + c) ν := (hi.sub' a.mass).add (integrable_const _)
  have ht : Integrable (fun y => A * |u y - c| + 2 * (f y - u y + c)) ν :=
    (hj.const_mul A).add (hk.const_mul 2)
  filter_upwards [(potential_mean a.meas a.mass).2.2,
    (potential_mean (measurable_const (a := c)) (integrable_const (μ := ν) c)).2.2]
    with z hz hz'
  have hs := Poisson.singular_integrable ν z
  rw [circlePotential, circlePotential, ← integral_sub hz hz', ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    (ht.add (hs.const_mul (2 * c * exp (-A / 2)))) ?_).trans ?_
  · let := Weighted.haar_nullSingleton ν
    filter_upwards [ν.ae_ne z] with y hy
    rw [← sub_mul]
    refine log_residual (a.nn y) hc (dist_pos.mpr hy.symm) ?_ hA
    change dist (z : ℂ) (y : ℂ) ≤ _
    rw [dist_eq_norm]
    simpa only [Circle.norm_coe, one_add_one_eq_two] using norm_sub_le (z : ℂ) (y : ℂ)
  simp only [Pi.add_apply]
  rw [integral_add ht (hs.const_mul _), integral_add (hj.const_mul _) (hk.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_add
      (hi.sub' a.mass) (integrable_const _), integral_sub hi a.mass, hm, sub_add_cancel,
    Poisson.integral_singular]
  exact le_rfl

end Thermal.Stability.Rate.Leading
