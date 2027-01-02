/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCountBound

@[expose] public section

/-!
# Pushforward of one sector

The labelled sector contributes its full measure after reindexing.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {n k l : ℕ} {I : Set Circle} {ν : Measure Circle} {Q : (Fin n → Circle) → ℝ}

theorem sector_map [SigmaFinite ν] (h : n = k + l) (hI : MeasurableSet I) (s : Label n k)
    (d : BlockLaw (configBase ν n) Q) :
    law (blocksBase ν k l) (sectorTerm h I s Q) =
      (law (configBase ν n) ((cell I s.val).indicator Q)).map (align h s) := by
  ext A hA
  have he := (align h s).measurable hA
  have hn : ∀ x, 0 ≤ (cell I s.val).indicator Q x :=
    fun _ => Set.indicator_nonneg (fun _ _ => d.nn _) _
  rw [Measure.map_apply (align h s).measurable hA,
    law_apply_real (sector_nonneg h I s d.nn) (sector_integrable h hI s d.integrable) hA,
    law_apply_real hn (d.integrable.indicator (measurable_cell hI _)) he,
    ← integral_indicator hA, ← integral_indicator he,
    ← (align_preserving ν h s).integral_comp']
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  by_cases ht : align h s x ∈ A
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (show x ∈ (align h s) ⁻¹' A from ht)]
    simp only [sectorTerm, Function.comp_apply, MeasurableEquiv.symm_apply_apply]
  rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (show x ∉ (align h s) ⁻¹' A from ht)]
end Thermal.Stability.Rate
