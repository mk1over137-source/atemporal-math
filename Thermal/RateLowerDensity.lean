/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RatePower

@[expose] public section

/-!
# A restricted singleton density

The lower cutoff keeps the negative power away from zero. The
integrability assertion is for each fixed positive cutoff.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Set

variable {m : ℕ} {γ d D : ℝ} {z : Circle} {ν : Measure Circle}

/-- Density on a single chord window with both angular branches. -/
def windowSlice (d D γ : ℝ) : Circle → ℝ :=
  (window D).indicator fun z => d / (8 * π) * dist z (-1) ^ (2 * γ - 2)

theorem windowSlice_measurable (d D γ : ℝ) : Measurable (windowSlice d D γ) := by
  apply Measurable.indicator _ (window_measurable D)
  fun_prop

theorem windowSlice_nonneg (hd : 0 ≤ d) (D γ : ℝ) (z : Circle) :
    0 ≤ windowSlice d D γ z :=
  indicator_nonneg (fun _ _ => by positivity) _

theorem windowSlice_support (h : 0 < windowSlice d D γ z) : z ∈ window D := by
  by_contra hz
  rw [windowSlice, indicator_of_notMem hz] at h
  exact (lt_irrefl _) h

theorem windowSlice_int [IsFiniteMeasure ν] (d : ℝ) (hD : 0 < D) (γ : ℝ) :
    Integrable (windowSlice d D γ) ν := by
  have hs : IsClosed (window D) := by
    rw [window, ofPred_and]
    exact (isClosed_le continuous_const (by fun_prop)).inter (isClosed_le (by fun_prop) continuous_const)
  rw [windowSlice, integrable_indicator_iff (window_measurable D)]
  apply ContinuousOn.integrableOn_compact hs.isCompact
  apply continuousOn_const.mul
  refine ContinuousOn.rpow_const (by fun_prop) (fun z hz => Or.inl ?_)
  exact (show 0 < dist z (-1) by linarith [hz.1]).ne'

theorem windowSlice_le (hm : 0 < m) (hd : 0 < d) (h : d ≤ D)
    (hγ : 0 ≤ γ) (hg : γ ≤ 1) (hz : z ∈ window D) :
    windowSlice d D γ z ≤
      poissonP (-south d) z ^ γ * (m * poissonP (south d) z) ^ (1 - γ) := by
  rw [windowSlice, indicator_of_mem hz]
  exact window_density hm hd h hγ hg hz

end Thermal.Stability.Rate
