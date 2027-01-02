/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCutEstimate

@[expose] public section

/-!
# The cost on a rectangular restriction

A selection for the full measure works for all pairs of measures
dominated separately by its restrictions, up to a factor of two.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Set

theorem crossAt_indicator (t : ℝ) :
    crossAt t = ((Metric.ball (1 : Circle) t) ×ˢ (Metric.ball (1 : Circle) t)ᶜ).indicator
      (fun z => crossLog z.1 z.2) := by
  ext z
  simp only [crossAt, indicator, mem_Ioc, mem_prod, mem_compl_iff, Metric.mem_ball, not_lt]

theorem crossAt_restrict (μ : Measure Circle) [IsFiniteMeasure μ] (t : ℝ) :
    (∫ z, crossAt t z ∂μ.prod μ) =
      ∫ z, crossLog z.1 z.2 ∂(μ.restrict (Metric.ball (1 : Circle) t)).prod
        (μ.restrict (Metric.ball (1 : Circle) t)ᶜ) := by
  have hm : MeasurableSet (Metric.ball (1 : Circle) t) := Metric.isOpen_ball.measurableSet
  rw [crossAt_indicator, integral_indicator (hm.prod hm.compl), Measure.prod_restrict]

variable {μ α β : Measure Circle} [IsFiniteMeasure μ] {t : ℝ}

theorem crossAt_domination (hi : Integrable (crossAt t) (μ.prod μ))
    (hα : α ≤ (2 : ENNReal) • μ.restrict (Metric.ball (1 : Circle) t))
    (hβ : β ≤ (2 : ENNReal) • μ.restrict (Metric.ball (1 : Circle) t)ᶜ) :
    (∫ z, crossLog z.1 z.2 ∂α.prod β) ≤ 4 * ∫ z, crossAt t z ∂μ.prod μ := by
  have hm : MeasurableSet (Metric.ball (1 : Circle) t) := Metric.isOpen_ball.measurableSet
  rw [crossAt_indicator, integrable_indicator_iff (hm.prod hm.compl),
    IntegrableOn, ← Measure.prod_restrict] at hi
  have h := Measure.prod_mono hα hβ
  rw [Measure.prod_smul_left, Measure.prod_smul_right] at h
  refine (integral_mono_measure h (ae_of_all _ fun z => crossLog_nonneg z.1 z.2)
    ((hi.smul_measure (by norm_num)).smul_measure (by norm_num))).trans_eq ?_
  rw [crossAt_restrict, integral_smul_measure, integral_smul_measure]
  norm_num
  ring
end Thermal.Stability.Rate
