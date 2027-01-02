/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCountShift

@[expose] public section

/-!
# All coordinate marginals commute with a label permutation
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {n k l : ℕ} {I : Set Circle} {ν : Measure Circle} {Q : (Fin n → Circle) → ℝ}

/-- Sum the n coordinate marginals with multiplicities. -/
def totalCoords (μ : Measure (Fin n → Circle)) : Measure Circle :=
  ∑ i : Fin n, μ.map fun x => x i

theorem totalCoords_align (h : n = k + l) (s : Label n k) (μ : Measure (Fin n → Circle)) :
    totalCoords μ = totalCoords ((μ.map (align h s)).map Prod.fst) +
      totalCoords ((μ.map (align h s)).map Prod.snd) := by
  unfold totalCoords
  rw [← (labelOrder h s).sum_comp (fun j => μ.map fun x => x j), Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Measure.map_map (measurable_pi_apply _) measurable_fst,
      Measure.map_map ((measurable_pi_apply _).comp measurable_fst) (align h s).measurable]
    exact congrArg (fun f => μ.map f) (funext fun x => ((align_coordinates h s x).1 i).symm)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.map_map (measurable_pi_apply _) measurable_snd,
    Measure.map_map ((measurable_pi_apply _).comp measurable_snd) (align h s).measurable]
  exact congrArg (fun f => μ.map f) (funext fun x => ((align_coordinates h s x).2 i).symm)

theorem totalCoords_sum {ι : Type*} [Fintype ι] (μ : ι → Measure (Fin n → Circle)) :
    totalCoords (∑ i, μ i) = ∑ i, totalCoords (μ i) := by
  unfold totalCoords
  simp_rw [Measure.map_finset_sum (measurable_pi_apply _).aemeasurable]
  exact Finset.sum_comm
end Thermal.Stability.Rate
