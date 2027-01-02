/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingNarrowSupport

@[expose] public section

/-!
# The narrow cut pays only for the second moment in its caps
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν μ : Measure Circle} {u : Circle → ℝ} {δ : ℝ}

private theorem narrow_pair (hδ : δ ≤ 1 / 2) (z : Circle × Circle) (hz : z.2 ∉ beltG δ) :
    crossAt δ z ≤ 8 * (axisCost z.1 + axisCost z.2) := by
  rw [crossAt]
  by_cases h : δ ∈ Ioc (dist z.1 1) (dist z.2 1)
  · rw [indicator_of_mem h]
    have hy : dist z.2 (-1) < δ := by
      by_contra hn
      exact hz fun he => he.elim (not_lt.mpr h.2) hn
    have hs := dist_triangle (1 : Circle) z.2 (-1)
    rw [opposite_distance, dist_comm (1 : Circle) z.2] at hs
    have ht := dist_triangle z.2 z.1 1
    rw [dist_comm z.2 z.1] at ht
    have hd : 1 ≤ dist z.1 z.2 := by linarith only [h.1, hy, hδ, hs, ht]
    refine (le_mul_of_one_le_left (crossLog_nonneg _ _) hd).trans
      ((length_crossLog _ _).trans ((antipodal_cost _ _).trans ?_))
    rw [mul_add]
    exact add_le_add (axis_left (by linarith only [h.1,hδ]))
      (axis_right (by linarith only [hy,hδ,hs]))
  rw [indicator_of_notMem h]
  exact mul_nonneg (by positivity) (add_nonneg (axisCost_nonneg _) (axisCost_nonneg _))

theorem narrow_cross_measure [IsFiniteMeasure μ] (hδ : δ ≤ 1 / 2)
    (hs : ∀ᵐ z ∂μ, z ∉ beltG δ) :
    restrictedCost μ (Metric.ball (1 : Circle) δ) ≤
      16 * μ.real univ * ∫ z, axisCost z ∂μ := by
  have hc : Measurable (crossAt δ) := by
    rw [crossAt_indicator]
    apply Measurable.indicator _ (measurableSet_ball.prod measurableSet_ball.compl)
    unfold crossLog
    fun_prop
  have hp : ∀ᵐ z ∂μ.prod μ, z.2 ∉ beltG δ :=
    Measure.quasiMeasurePreserving_snd.ae hs
  have he := hp.mono fun z hz => narrow_pair hδ z hz
  have hi := (axis_pair_int μ).mono' hc.aestronglyMeasurable
    (he.mono fun z hz => (Real.norm_of_nonneg (crossAt_nonneg _ _)).trans_le hz)
  rw [restrictedCost, ← crossAt_restrict, ← axis_pair_average]
  exact integral_mono_ae hi (axis_pair_int μ) he

theorem narrow_cross (du : Profile ν u) (hδ : δ ≤ 1 / 2)
    (hs : ∀ᵐ z ∂law ν u, z ∉ beltG δ) :
    restrictedCost (law ν u) (Metric.ball (1 : Circle) δ) ≤
      16 * (∫ z, u z ∂ν) * axisMoment ν u := by
  let _ : IsFiniteMeasure (law ν u) :=
    isFiniteMeasure_withDensity_ofReal du.mass.hasFiniteIntegral
  have h := narrow_cross_measure hδ hs
  rw [law_mass du.nn du.mass, integral_law ν du.meas du.nn] at h
  simpa only [smul_eq_mul, mul_comm (u _), axisMoment] using h

end Thermal.Stability.Rate.Leading
