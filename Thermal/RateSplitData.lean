/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCutMain

@[expose] public section

/-!
# Probability densities and the two coordinate blocks

Use the real integral throughout. Values on null sections will be
irrelevant to the measure and entropy statements.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

/-- A probability density with integrable entropy on its given base. -/
structure BlockLaw {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) : Prop where
  meas : Measurable f
  nn : ∀ x, 0 ≤ f x
  one : (∫ x, f x ∂μ) = 1
  ent : Integrable (fun x => f x * log (f x)) μ

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {q : X × Y → ℝ}

theorem BlockLaw.integrable {f : X → ℝ} (d : BlockLaw μ f) : Integrable f μ :=
  Integrable.of_integral_ne_zero (d.one.trans_ne one_ne_zero)

/-- First block density by integration over the second block. -/
def firstBlock (ν : Measure Y) (q : X × Y → ℝ) (x : X) : ℝ := ∫ y, q (x, y) ∂ν

/-- Second block density by integration over the first block. -/
def secondBlock (μ : Measure X) (q : X × Y → ℝ) (y : Y) : ℝ := ∫ x, q (x, y) ∂μ

theorem firstBlock_measurable [SFinite ν] (h : Measurable q) :
    Measurable (firstBlock ν q) :=
  h.stronglyMeasurable.integral_prod_right'.measurable

theorem secondBlock_measurable [SFinite μ] (h : Measurable q) :
    Measurable (secondBlock μ q) :=
  h.stronglyMeasurable.integral_prod_left'.measurable
end Thermal.Stability.Rate
