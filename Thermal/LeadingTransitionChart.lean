/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTransitionMass

@[expose] public section

/-!
# The inverse cumulative angular mass
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Transition

open Cap

variable {g d t u : ℝ}

/-- Use an exact cumulative integral so no case split on g is needed. -/
def cdf (g d t : ℝ) := area g d t / area g d π

private theorem cdf_deriv (g : ℝ) (hd : 0 < d) (ht : t ∈ Icc (0 : ℝ) π) :
    HasDerivAt (cdf g d) ((d + t) ^ (-2 * g) / area g d π) t := by
  have hp := add_pos_of_pos_of_nonneg hd ht.1
  have hm : Measurable (fun s : ℝ => s ^ (-2 * g)) := by fun_prop
  have h := intervalIntegral.integral_hasDerivAt_right (powers_int g hd hp)
    hm.stronglyMeasurable.stronglyMeasurableAtFilter
    (continuousAt_id.rpow_const (Or.inl hp.ne'))
  have hu := (h.comp t ((hasDerivAt_id' t).const_add d)).div_const (area g d π)
  rw [mul_one] at hu
  exact hu

theorem cdf_strict (g : ℝ) (hd : 0 < d) : StrictMonoOn (cdf g d) (Icc 0 π) := by
  intro s hs t ht hst
  have h := powers_pos g (add_pos_of_pos_of_nonneg hd hs.1) (add_lt_add_right hst d)
  have he := intervalIntegral.integral_add_adjacent_intervals
    (powers_int g hd (add_pos_of_pos_of_nonneg hd hs.1))
    (powers_int g (add_pos_of_pos_of_nonneg hd hs.1) (add_pos_of_pos_of_nonneg hd ht.1))
  apply div_lt_div_of_pos_right _ (area_pos g hd)
  change area g d s < area g d t
  rw [area, area, ← he]
  exact lt_add_of_pos_right _ h

theorem cdf_image (g : ℝ) (hd : 0 < d) : cdf g d '' Icc 0 π = Icc 0 1 := by
  have hc : ContinuousOn (cdf g d) (Icc 0 π) :=
    fun _ ht => (cdf_deriv g hd ht).continuousAt.continuousWithinAt
  rw [hc.image_Icc_of_monotoneOn pi_pos.le (cdf_strict g hd).monotoneOn, cdf, cdf,
    div_self (area_pos g hd).ne', area, add_zero, intervalIntegral.integral_same, zero_div]

/-- Project a real argument onto the unit interval before taking the quantile. -/
def clip (u : ℝ) := min (max u 0) 1

/-- Quantile at a given fraction, extended by constants outside the unit interval. -/
def phase (g d u : ℝ) := Function.invFunOn (cdf g d) (Icc 0 π) (clip u)

private theorem clip_mem (g : ℝ) (hd : 0 < d) (u : ℝ) : clip u ∈ cdf g d '' Icc 0 π := by
  rw [cdf_image g hd]
  exact ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

private theorem clip_id (hu : u ∈ Icc (0 : ℝ) 1) : clip u = u :=
  (congrArg (min · 1) (max_eq_left hu.1)).trans (min_eq_left hu.2)

theorem phase_range (g : ℝ) (hd : 0 < d) (u : ℝ) : phase g d u ∈ Icc 0 π :=
  Function.invFunOn_mem (clip_mem g hd u)

private theorem phase_cdf (g : ℝ) (hd : 0 < d) (u : ℝ) : cdf g d (phase g d u) = clip u :=
  Function.invFunOn_eq (clip_mem g hd u)

theorem phase_area (g : ℝ) (hd : 0 < d) (hu : u ∈ Icc (0 : ℝ) 1) :
    area g d (phase g d u) = u * area g d π := by
  exact (div_eq_iff (area_pos g hd).ne').mp ((phase_cdf g hd u).trans (clip_id hu))

theorem phase_meas (g : ℝ) (hd : 0 < d) : Measurable (phase g d) := by
  apply Monotone.measurable
  intro s t hst
  rw [← (cdf_strict g hd).le_iff_le (phase_range g hd s) (phase_range g hd t),
    phase_cdf g hd, phase_cdf g hd, clip, clip]
  gcongr

theorem phase_inverse (g : ℝ) (hd : 0 < d) (ht : t ∈ Icc (0 : ℝ) π) :
    phase g d (cdf g d t) = t := by
  have hu : cdf g d t ∈ Icc 0 1 := cdf_image g hd ▸ mem_image_of_mem (cdf g d) ht
  rw [phase, clip_id hu]
  exact (cdf_strict g hd).injOn.leftInvOn_invFunOn ht

/-- Remove the singular normalizing factor by an exact substitution. -/
theorem phase_integral (g : ℝ) (hd : 0 < d) (f : ℝ → ℝ) :
    (∫ u in Icc (0 : ℝ) 1,
      (d + phase g d u) ^ (2 * g) * f (phase g d u)) =
        (∫ t in Icc (0 : ℝ) π, f t) / area g d π := by
  rw [← cdf_image g hd,
    integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Icc
      (fun _ ht => (cdf_deriv g hd ht).hasDerivWithinAt) (cdf_strict g hd).monotoneOn,
    ← integral_div]
  refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  rw [smul_eq_mul, phase_inverse g hd ht, div_mul_eq_mul_div, ← mul_assoc,
    ← Real.rpow_add (add_pos_of_pos_of_nonneg hd ht.1), neg_mul, neg_add_cancel,
    Real.rpow_zero, one_mul]

end Thermal.Stability.Rate.Leading.Transition
