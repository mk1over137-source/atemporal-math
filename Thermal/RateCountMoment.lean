/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCountScalar

@[expose] public section

/-!
# Summing aligned sectors recovers the full intensity

This identity retains the original measure even if individual labels have different laws.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {n k l : ℕ} {I : Set Circle} {ν : Measure Circle} {Q : (Fin n → Circle) → ℝ}

theorem sector_law_sum (k : ℕ) (hI : MeasurableSet I) (d : BlockLaw (configBase ν n) Q)
    (hs : ∀ᵐ x ∂configBase ν n, Q x ≠ 0 → x ∈ countSet n k I) :
    law (configBase ν n) Q =
      ∑ s : Label n k, law (configBase ν n) ((cell I s.val).indicator Q) := by
  rw [← law_sum (p := fun s : Label n k => (cell I s.val).indicator Q) _
    (fun s => d.meas.indicator (measurable_cell hI _))
    (fun _ _ => Set.indicator_nonneg (fun _ _ => d.nn _) _)]
  apply withDensity_congr_ae
  filter_upwards [hs] with x hx
  simp only [sum_cell]
  by_cases he : Q x = 0
  · simp [Set.indicator, he]
  rw [Set.indicator_of_mem (hx he)]

theorem sorted_total [SigmaFinite ν] (h : n = k + l) (hI : MeasurableSet I)
    (d : BlockLaw (configBase ν n) Q)
    (hs : ∀ᵐ x ∂configBase ν n, Q x ≠ 0 → x ∈ countSet n k I) :
    intensity ν Q =
      totalCoords ((law (blocksBase ν k l) (sorted h I Q)).map Prod.fst) +
        totalCoords ((law (blocksBase ν k l) (sorted h I Q)).map Prod.snd) := by
  change totalCoords (law (configBase ν n) Q) = _
  unfold sorted
  rw [sector_law_sum k hI d hs, totalCoords_sum,
    law_sum _ (fun s => sector_measurable h hI s d.meas)
      (fun s => sector_nonneg h I s d.nn),
    Measure.map_finset_sum measurable_fst.aemeasurable,
    Measure.map_finset_sum measurable_snd.aemeasurable,
    totalCoords_sum, totalCoords_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [sector_map h hI s d]
  exact totalCoords_align h s _
end Thermal.Stability.Rate
