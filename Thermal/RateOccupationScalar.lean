/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateOccupationData

@[expose] public section

/-!
# Products of intensities for independent configurations
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {k l : ℕ} {μ : Measure (Fin k → Circle)} {ξ : Measure (Fin l → Circle)}

/-- Select a pair with one label from each group. -/
def pickPair (p : Fin k × Fin l) (z : (Fin k → Circle) × (Fin l → Circle)) :=
  (z.1 p.1, z.2 p.2)

theorem pickPair_measurable (p : Fin k × Fin l) : Measurable (pickPair p) :=
  ((measurable_pi_apply _).comp measurable_fst).prodMk
    ((measurable_pi_apply _).comp measurable_snd)

theorem independent_pairs (μ : Measure (Fin k → Circle)) (ξ : Measure (Fin l → Circle))
    [IsFiniteMeasure ξ] :
    (totalCoords μ).prod (totalCoords ξ) =
      ∑ p : Fin k × Fin l, (μ.prod ξ).map (pickPair p) := by
  unfold totalCoords
  rw [← Measure.sum_fintype, ← Measure.sum_fintype, Measure.prod_sum, Measure.sum_fintype]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact Measure.map_prod_map μ ξ (measurable_pi_apply p.1) (measurable_pi_apply p.2)

theorem independent_cross [IsFiniteMeasure ξ]
    (hi : Integrable (fun z : Circle × Circle => -log (dist z.1 z.2))
      ((totalCoords μ).prod (totalCoords ξ))) :
    Integrable rawCross (μ.prod ξ) ∧ (∫ z, rawCross z ∂μ.prod ξ) =
      ∫ z, -log (dist z.1 z.2) ∂(totalCoords μ).prod (totalCoords ξ) := by
  let T := fun z : Circle × Circle => -log (dist z.1 z.2)
  have hm : Measurable T := by unfold T; fun_prop
  have hr : rawCross (k := k) (l := l) = fun z => ∑ p, T (pickPair p z) := by
    funext z
    rw [Fintype.sum_prod_type]
    rfl
  rw [independent_pairs] at hi ⊢
  have hh := integrable_finsetSum_measure.mp hi
  have h (p : Fin k × Fin l) (hp : p ∈ Finset.univ) :
      Integrable (fun z => T (pickPair p z)) (μ.prod ξ) :=
    (integrable_map_measure hm.aestronglyMeasurable (pickPair_measurable p).aemeasurable).mp
      (hh p hp)
  rw [hr, integral_finsetSum_measure hh, integral_finsetSum _ h]
  refine ⟨integrable_finsetSum _ h, Finset.sum_congr rfl fun p _ => ?_⟩
  exact (integral_map (pickPair_measurable p).aemeasurable hm.aestronglyMeasurable).symm
end Thermal.Stability.Rate
