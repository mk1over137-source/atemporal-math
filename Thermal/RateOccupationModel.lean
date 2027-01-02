/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateOccupationBound

@[expose] public section

/-!
# Integrability of the three interactions

Extract each term between a constant and the integrable total plus a constant.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {n k l : ℕ}

theorem totalPair_parts {μ : Measure ((Fin k → Circle) × (Fin l → Circle))}
    [IsFiniteMeasure μ] (hi : Integrable totalPair μ) :
    Integrable (fun z => pairSum z.1) μ ∧ Integrable (fun z => pairSum z.2) μ ∧
      Integrable rawCross μ := by
  have hl : Integrable (fun z => pairSum z.1) μ := by
    refine integrable_of_le_of_le (pairs_measurable.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun z => pairs_floor z.1) ?_ (integrable_const _)
      (hi.add (integrable_const ((l * (l : ℝ) * log 2) / 2 + (k : ℝ) * l * log 2)))
    refine ae_of_all _ fun z => ?_
    simp only [Pi.add_apply, totalPair]
    linarith only [pairs_floor z.2, rawCross_floor z]
  have hr : Integrable (fun z => pairSum z.2) μ := by
    refine integrable_of_le_of_le (pairs_measurable.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun z => pairs_floor z.2) ?_ (integrable_const _)
      (hi.add (integrable_const ((k * (k : ℝ) * log 2) / 2 + (k : ℝ) * l * log 2)))
    refine ae_of_all _ fun z => ?_
    simp only [Pi.add_apply, totalPair]
    linarith only [pairs_floor z.1, rawCross_floor z]
  refine ⟨hl, hr, (hi.sub (hl.add hr)).congr ?_⟩
  exact ae_of_all _ fun z => add_sub_cancel_left (pairSum z.1 + pairSum z.2) (rawCross z)
end Thermal.Stability.Rate
