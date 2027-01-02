/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateGroup

@[expose] public section

/-!
# The retained density on the group coordinates

Cut the group law down to its closed cap event. Keep the density in
the original coordinates so it can be multiplied by a singleton factor.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Set

variable {m : ℕ} {γ d D : ℝ} {b : ℂ} {ν : Measure Circle}

/-- A group density before normalizing the cap restriction. -/
def groupSlice (m : ℕ) (γ : ℝ) (hb : ‖b‖ < 1) (D : ℝ) :=
  (groupBall m D).indicator (ensembleAt m γ hb)

theorem groupSlice_measurable (m : ℕ) (hγ : 0 ≤ γ) (hb : ‖b‖ < 1) (D : ℝ) :
    Measurable (groupSlice m γ hb D) :=
  (ensembleAt_continuous m hγ hb).measurable.indicator (groupBall_measurable m D)

theorem groupSlice_nonneg (γ : ℝ) (hb : ‖b‖ < 1) (D : ℝ) (y : Fin m → Circle) :
    0 ≤ groupSlice m γ hb D y :=
  indicator_nonneg (fun _ _ => ensembleAt_nonneg γ hb _) _

theorem groupSlice_le (γ : ℝ) (hb : ‖b‖ < 1) (D : ℝ) (y : Fin m → Circle) :
    groupSlice m γ hb D y ≤ ensembleAt m γ hb y :=
  indicator_le_self' (fun _ _ => ensembleAt_nonneg γ hb _) y

theorem groupSlice_support (hb : ‖b‖ < 1) {y : Fin m → Circle}
    (h : 0 < groupSlice m γ hb D y) : y ∈ groupBall m D := by
  by_contra hy
  rw [groupSlice, indicator_of_notMem hy] at h
  exact (lt_irrefl _) h

theorem groupSlice_int [IsFiniteMeasure ν] (m : ℕ) (hγ : 0 ≤ γ) (hb : ‖b‖ < 1) (D : ℝ) :
    Integrable (groupSlice m γ hb D) (Measure.pi fun _ => ν) :=
  ((ensembleAt_continuous m hγ hb).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).indicator (groupBall_measurable m D)

theorem groupSlice_mass [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (hm : 0 < m) (hγ : 0 ≤ γ) (hb : ‖south d‖ < 1)
    (h : groupRadius m * d ≤ 1) :
    13 / 16 ≤ ∫ y, groupSlice m γ hb (groupRadius m * d) y ∂Measure.pi (fun _ => ν) := by
  rw [groupSlice, ← law_indicator _ (ensembleAt_continuous m hγ hb).measurable
    (ensembleAt_nonneg γ hb) (groupBall_measurable m _)]
  exact groupBall_mass hν hm hb h hγ

end Thermal.Stability.Rate
