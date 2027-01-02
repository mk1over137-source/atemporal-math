/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateRadial

@[expose] public section

/-!
# A cap probability from one wider Poisson law

Only a single projection is used for each term of the union bound.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius Set

theorem law_indicator {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : X → ℝ} (hf : Measurable f) (hp : ∀ x, 0 ≤ f x)
    {s : Set X} (hs : MeasurableSet s) :
    (law μ f).real s = ∫ x, s.indicator f x ∂μ := by
  rw [← integral_indicator_one hs, integral_law μ hf hp]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  by_cases h : x ∈ s <;> simp [h]

variable {d D : ℝ} {ν : Measure Circle}

/-- Outside the closed chord ball of radius D at the negative pole. -/
def outside (D : ℝ) : Set Circle := {z | D < dist z (-1)}

theorem outside_measurable (D : ℝ) : MeasurableSet (outside D) :=
  measurableSet_lt measurable_const (by fun_prop)

theorem poissonP_int [IsFiniteMeasure ν] {a : ℂ} (ha : ‖a‖ < 1) :
    Integrable (poissonP a) ν :=
  (K_int ν ha).const_mul (2 * π)⁻¹

variable [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)

include hν

theorem poissonP_tail (hd : 0 < d) (hg : d ≤ 1 / 2) (hD : 0 < D) (h : D ≤ 1) :
    (law ν (poissonP (south d))).real (outside D) ≤ 3 * d / D := by
  have ha := south_interior hd (by linarith)
  have hb := south_interior hD h
  rw [law_indicator ν (poissonP_continuous ha).measurable
    (fun z => (poissonP_pos ha z).le) (outside_measurable D)]
  have he : (∫ z, 3 * d / D * poissonP (south D) z ∂ν) = 3 * d / D := by
    rw [integral_const_mul, poissonP_mass ν hν hb, mul_one]
  refine le_trans ?_ he.le
  refine integral_mono ((poissonP_int ha).indicator (outside_measurable D))
    ((poissonP_int hb).const_mul _) ?_
  intro z
  by_cases hz : z ∈ outside D
  · rw [indicator_of_mem hz]
    exact poissonP_widen hd hg hD h (le_of_lt hz)
  rw [indicator_of_notMem hz]
  exact mul_nonneg (by positivity) (poissonP_pos hb z).le

end Thermal.Stability.Rate
