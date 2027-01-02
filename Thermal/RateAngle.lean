/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RatePoisson
public import Thermal.EqualDiskLaw

@[expose] public section

/-!
# The ensemble shifted to one disk parameter

An arbitrary coordinate of the shifted ensemble has the same law as
one Poisson probability. The Jacobian uses the forward shift, while
the probability measure is the image under its inverse.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius Set

variable {a b : ℂ} {m : ℕ} {γ : ℝ}

/-- Density on the circle with angular measure of total mass 2π. -/
def poissonP (a : ℂ) (z : Circle) : ℝ := (2 * π)⁻¹ * K a z

theorem poissonP_continuous (ha : ‖a‖ < 1) : Continuous (poissonP a) :=
  continuous_const.mul (K_continuous ha)

theorem poissonP_pos (ha : ‖a‖ < 1) (z : Circle) : 0 < poissonP a z :=
  mul_pos (inv_pos.mpr two_pi_pos) (K_pos ha z)

/-- Pull the ensemble density back under the common shift. -/
def ensembleAt (m : ℕ) (γ : ℝ) (hb : ‖b‖ < 1) (y : Fin m → Circle) : ℝ :=
  jac b y * Sharp.P m γ (shifts hb y)

theorem ensembleAt_continuous (m : ℕ) (hγ : 0 ≤ γ) (hb : ‖b‖ < 1) :
    Continuous (ensembleAt m γ hb) :=
  (jac_continuous hb).mul ((Sharp.P_continuous m hγ).comp (shifts_continuous hb))

theorem ensembleAt_nonneg (γ : ℝ) (hb : ‖b‖ < 1) (y : Fin m → Circle) :
    0 ≤ ensembleAt m γ hb y :=
  mul_nonneg (jac_pos hb y).le (Sharp.P_nonneg _ _ _)

variable (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)

theorem ensembleAt_map (m : ℕ) (hγ : 0 ≤ γ) (hb : ‖b‖ < 1) :
    (law (Measure.pi fun _ => ν) (ensembleAt m γ hb)).map (shifts hb) =
      ensemble ν (chordProduct (n := m)) γ (angleCost m γ) :=
  (configuration ν hb).density_map (ensembleAt_continuous m hγ hb).measurable
    (Sharp.P_continuous m hγ).measurable (fun _ => rfl)

include hν

theorem poissonP_mass (ha : ‖a‖ < 1) : (∫ z, poissonP a z ∂ν) = 1 := by
  unfold poissonP
  rw [integral_const_mul, kernel_mass ν ha, hν, inv_mul_cancel₀ two_pi_pos.ne']

theorem poissonP_probability (ha : ‖a‖ < 1) : IsProbabilityMeasure (law ν (poissonP a)) := by
  have hi := (K_int ν ha).const_mul (2 * π)⁻¹
  constructor
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (show Integrable (poissonP a) ν from hi)
      (ae_of_all _ fun z => (poissonP_pos ha z).le), poissonP_mass ν hν ha, ENNReal.ofReal_one]

theorem ensembleAt_probability (m : ℕ) (hγ : 0 ≤ γ) (hb : ‖b‖ < 1) :
    IsProbabilityMeasure (law (Measure.pi fun _ => ν) (ensembleAt m γ hb)) := by
  apply (Measure.isProbabilityMeasure_map_iff (shifts_continuous hb).measurable.aemeasurable).mp
  rw [ensembleAt_map ν m hγ hb]
  exact Dyson.ensemble_probability ν hν m hγ

theorem poissonP_map (ha : ‖a‖ < 1) :
    (law ν (poissonP a)).map (shift ha) = (ν univ)⁻¹ • ν := by
  unfold poissonP
  rw [law_scale _ (K_continuous ha).measurable (inv_pos.mpr two_pi_pos).le,
    Measure.map_smul _ (shift_continuous ha).measurable.aemeasurable, ENNReal.ofReal_inv_of_pos
      two_pi_pos, ← hν, ofReal_measureReal (measure_ne_top ν univ), law, map_kernel ν ha]

theorem ensembleAt_projection (hγ : 0 ≤ γ) (hb : ‖b‖ < 1) (j : Fin m) :
    (law (Measure.pi fun _ => ν) (ensembleAt m γ hb)).map (fun y => y j) =
      law ν (poissonP b) := by
  have h := Sharp.projection ν hν hγ j
  rw [← ensembleAt_map ν m hγ hb, ← poissonP_map ν hν hb,
    Measure.map_map (measurable_pi_apply j) (shifts_continuous hb).measurable] at h
  have e := congrArg (Measure.map (shift (a := -b) (by rwa [norm_neg]))) h
  rw [Measure.map_map (shift_continuous _).measurable
      ((measurable_pi_apply j).comp (shifts_continuous hb).measurable),
    Measure.map_map (shift_continuous _).measurable (shift_continuous hb).measurable,
    (shift_left hb).id, Measure.map_id] at e
  have he : shift (a := -b) (by rwa [norm_neg]) ∘ ((fun y => y j) ∘ shifts hb) =
      fun y : Fin m → Circle => y j :=
    funext fun y => shift_left hb (y j)
  rwa [he] at e

end Thermal.Stability.Rate
