/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCountMain

@[expose] public section

/-!
# Restriction of a finite entropy law to a labelled sector
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}

theorem law_restrict (μ : Measure X) (f : X → ℝ) {s : Set X} (hs : MeasurableSet s) :
    law μ (s.indicator f) = (law μ f).restrict s := by
  unfold law
  rw [restrict_withDensity hs, ← withDensity_indicator hs]
  congr 1
  funext x
  by_cases hx : x ∈ s <;> simp [hx]

theorem BlockLaw.prob (d : BlockLaw μ f) : IsProbabilityMeasure (law μ f) := by
  refine ⟨?_⟩
  rw [law_apply_real d.nn d.integrable MeasurableSet.univ, setIntegral_univ, d.one,
    ENNReal.ofReal_one]

theorem Profile.indicator {ν : Measure Circle} [IsFiniteMeasure ν] {u : Circle → ℝ}
    (d : Profile ν u) {I : Set Circle} (hI : MeasurableSet I) :
    Profile ν (I.indicator u) :=
  d.subprofile (d.meas.indicator hI) (Set.indicator_nonneg fun _ _ => d.nn _)
    (fun x => by by_cases hx : x ∈ I <;> simp [hx, d.nn])

theorem block_of_circle {n : ℕ} {ν : Measure Circle} {u : Circle → ℝ}
    {Q : (Fin n → Circle) → ℝ} (d : CircleData ν Q u) : BlockLaw (configBase ν n) Q :=
  ⟨d.hP, d.hp, d.h1, d.hE⟩
end Thermal.Stability.Rate
