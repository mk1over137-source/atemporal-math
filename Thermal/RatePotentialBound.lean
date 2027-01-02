/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RatePotentialScalar

@[expose] public section

/-!
# A bound in the uniform reference frame

The inverse square-root moment has the same value at every point.
Only the reference height and the relative entropy enter.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Cutoff

variable {ν : Measure Circle} [ν.IsHaarMeasure] {u : Circle → ℝ} {c : ℝ}

theorem uniform_potential (hν : ν.real Set.univ = 2 * π)
    (a : Profile ν u) (hc : 0 < c) (x : Circle) :
    |circlePotential ν u x| ≤
      2 * relative ν u (fun _ => c) + 2 * c * (2 * π) + 2 * c * chordMass ν := by
  let f y := u y * log (u y / c)
  have hr := reference_continuous continuous_const (fun _ => hc) a.mass
  have hi : Integrable f ν := (relative_eq a.nn (ae_of_all _ hr.support) a.ent hr.cross).1
  have hs := Poisson.singular_integrable ν x
  have hk : Integrable (fun y => 2 * f y + 2 * c) ν :=
    (hi.const_mul 2).add (integrable_const _)
  have hm : Integrable
      (fun y => 2 * f y + 2 * c + 2 * c * dist x y ^ (-(1 / 2 : ℝ))) ν :=
    hk.add (hs.const_mul _)
  rw [circlePotential, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hm ?_).trans ?_
  · let := Weighted.haar_nullSingleton ν
    filter_upwards [ν.ae_ne x] with y hy
    apply likelihood_chord (a.nn y) hc (dist_pos.mpr hy.symm)
    change dist (x : ℂ) (y : ℂ) ≤ _
    rw [dist_eq_norm]
    simpa only [Circle.norm_coe, one_add_one_eq_two] using norm_sub_le (x : ℂ) (y : ℂ)
  rw [integral_add hk (hs.const_mul _), integral_add (hi.const_mul 2) (integrable_const _),
    integral_const_mul, integral_const_mul (2 * c), integral_const, smul_eq_mul, hν,
    Poisson.integral_singular, mul_comm (2 * π) (2 * c)]
  exact le_rfl

end Thermal.Stability.Rate
