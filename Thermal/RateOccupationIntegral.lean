/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateOccupationLaw
public import Thermal.RateOccupationBound

@[expose] public section

/-!
# Pair interaction on a projected block
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {n k l : ℕ} {ν : Measure Circle} {I : Set Circle}
  {Q : (Fin n → Circle) → ℝ} {u : Circle → ℝ}

/-- Expectation of the interaction over unordered pairs in a single configuration. -/
def pairMean (ν : Measure Circle) (Q : (Fin n → Circle) → ℝ) :=
  ∫ x, Q x * pairSum x ∂configBase ν n

theorem projected_pair {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X → Fin n → Circle} (hT : Measurable T) (d : BlockLaw (configBase ν n) Q)
    (he : μ.map T = law (configBase ν n) Q) (hi : Integrable (fun x => pairSum (T x)) μ) :
    Integrable (fun x => Q x * pairSum x) (configBase ν n) ∧
      (∫ x, pairSum (T x) ∂μ) = pairMean ν Q := by
  constructor
  · rw [← integrable_law d.meas d.nn, ← he,
      integrable_map_measure pairs_measurable.aestronglyMeasurable hT.aemeasurable]
    exact hi
  rw [← integral_map hT.aemeasurable pairs_measurable.aestronglyMeasurable, he,
    integral_law _ d.meas d.nn]
  rfl

theorem block_data (d : BlockLaw (configBase ν n) Q) (du : Profile ν u)
    (hm : intensity ν Q = law ν u) (hi : Integrable (fun x => Q x * pairSum x) (configBase ν n)) :
    CircleData ν Q u :=
  ⟨du.meas, du.nn, d.meas, d.nn, hm, d.one, d.ent, hi, du.ent⟩
end Thermal.Stability.Rate
