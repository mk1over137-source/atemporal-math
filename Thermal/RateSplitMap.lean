/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSplitIntegral

@[expose] public section

/-!
# The marginal measures of a block density

Integration against the marginal density represents the coordinate
pushforward on every measurable set.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Set

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {q : X × Y → ℝ}

theorem law_apply_real {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) (hi : Integrable f μ)
    {s : Set X} (hs : MeasurableSet s) :
    law μ f s = ENNReal.ofReal (∫ x in s, f x ∂μ) := by
  rw [law, withDensity_apply _ hs,
    ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ hf)]

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem BlockLaw.map_first (d : BlockLaw (μ.prod ν) q) :
    (law (μ.prod ν) q).map Prod.fst = law μ (firstBlock ν q) := by
  ext s hs
  have hm : MeasurableSet (Prod.fst ⁻¹' s : Set (X × Y)) := measurable_fst hs
  rw [Measure.map_apply measurable_fst hs, law_apply_real d.nn d.integrable hm,
    law_apply_real d.first.nn d.first.integrable hs, ← integral_indicator hm, ← integral_indicator hs,
    integral_prod _ (d.integrable.indicator hm)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ s <;> simp [hx, firstBlock, Set.indicator]

theorem BlockLaw.map_second (d : BlockLaw (μ.prod ν) q) :
    (law (μ.prod ν) q).map Prod.snd = law ν (secondBlock μ q) := by
  ext s hs
  have hm : MeasurableSet (Prod.snd ⁻¹' s : Set (X × Y)) := measurable_snd hs
  rw [Measure.map_apply measurable_snd hs, law_apply_real d.nn d.integrable hm,
    law_apply_real d.second.nn d.second.integrable hs, ← integral_indicator hm, ← integral_indicator hs,
    integral_prod_symm _ (d.integrable.indicator hm)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ s <;> simp [hy, secondBlock, Set.indicator]
end Thermal.Stability.Rate
