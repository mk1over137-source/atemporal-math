/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSplitControl

@[expose] public section

/-!
# Block projections after forgetting a discrete label

Neither equal label probabilities nor independence of the two
blocks is assumed. Dependence can only strengthen the lower bound.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ι X Y : Type*} [Fintype ι] [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem block_projection {p : ι → X × Y → ℝ}
    (hm : ∀ i, Measurable (p i)) (hn : ∀ i z, 0 ≤ p i z)
    (he : ∀ i, Integrable (fun z => p i z * log (p i z)) (μ.prod ν))
    (h₁ : (∫ z, ∑ i, p i z ∂μ.prod ν) = 1) :
    let q z := ∑ i, p i z
    let f := firstBlock ν q
    let g := secondBlock μ q
    BlockLaw (μ.prod ν) q ∧ BlockLaw μ f ∧ BlockLaw ν g ∧
      (law (μ.prod ν) q).map Prod.fst = law μ f ∧
      (law (μ.prod ν) q).map Prod.snd = law ν g ∧
      ent μ f + ent ν g ≤ (∑ i, ent (μ.prod ν) (p i)) + log (Fintype.card ι) := by
  obtain ⟨d, ht⟩ := merge_sectors hm hn he h₁
  exact ⟨d, d.first, d.second, d.map_first, d.map_second,
    (sub_nonneg.mp d.block_entropy.1).trans ht⟩
end Thermal.Stability.Rate
