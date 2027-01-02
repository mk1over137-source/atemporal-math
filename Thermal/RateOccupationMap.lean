/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateOccupationLaw

@[expose] public section

/-!
# Integrating an observable unchanged by sector alignment

Integrability is transferred before splitting the integral over the finite family.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {n k l : ℕ} {ν : Measure Circle} {I : Set Circle}
  {Q : (Fin n → Circle) → ℝ} {u : Circle → ℝ}

theorem sorted_observable [SigmaFinite ν] (h : n = k + l) (hI : MeasurableSet I)
    (d : BlockLaw (configBase ν n) Q)
    (hs : ∀ᵐ x ∂configBase ν n, Q x ≠ 0 → x ∈ countSet n k I)
    {T : (Fin k → Circle) × (Fin l → Circle) → ℝ} {F : (Fin n → Circle) → ℝ}
    (ht : Measurable T) (he : ∀ s : Label n k, ∀ x, T (align h s x) = F x)
    (hi : Integrable F (law (configBase ν n) Q)) :
    Integrable T (law (blocksBase ν k l) (sorted h I Q)) ∧
      (∫ z, T z ∂law (blocksBase ν k l) (sorted h I Q)) =
        ∫ x, F x ∂law (configBase ν n) Q := by
  let μ := fun s : Label n k => law (configBase ν n) ((cell I s.val).indicator Q)
  have hm : law (configBase ν n) Q = ∑ s, μ s := sector_law_sum k hI d hs
  have ht' : law (blocksBase ν k l) (sorted h I Q) = ∑ s, (μ s).map (align h s) := by
    unfold sorted
    rw [law_sum _ (fun s => sector_measurable h hI s d.meas)
      (fun s => sector_nonneg h I s d.nn)]
    exact Finset.sum_congr rfl fun s _ => sector_map h hI s d
  rw [hm] at hi
  have hi' := integrable_finsetSum_measure.mp hi
  have hj (s : Label n k) (hs' : s ∈ Finset.univ) : Integrable T ((μ s).map (align h s)) := by
    rw [integrable_map_measure ht.aestronglyMeasurable (align h s).measurable.aemeasurable,
      show T ∘ align h s = F from funext (he s)]
    exact hi' s hs'
  rw [ht', hm, integral_finsetSum_measure hj, integral_finsetSum_measure hi']
  refine ⟨integrable_finsetSum_measure.mpr hj, Finset.sum_congr rfl fun s _ => ?_⟩
  rw [integral_map (align h s).measurable.aemeasurable ht.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ (he s))
end Thermal.Stability.Rate
