/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCountMap

@[expose] public section

/-!
# Sector densities on a common product base

Use the inverse of the coordinate map on the density restricted
to a label. This works for unnormalised and even empty sectors.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

/-- The full angular base on n ordered labels. -/
abbrev configBase (ν : Measure Circle) (n : ℕ) : Measure (Fin n → Circle) :=
  Measure.pi fun _ => ν

/-- The ambient product measure for two blocks. -/
abbrev blocksBase (ν : Measure Circle) (k l : ℕ) :=
  (configBase ν k).prod (configBase ν l)

variable {n k l : ℕ} {I : Set Circle} {ν : Measure Circle} {Q : (Fin n → Circle) → ℝ}

/-- A density transported from one labelled sector into block order. -/
def sectorTerm (h : n = k + l) (I : Set Circle) (s : Label n k) (Q : (Fin n → Circle) → ℝ) :=
  (cell I s.val).indicator Q ∘ (align h s).symm

/-- Sum over the possible sets of labels, keeping the two blocks in order. -/
def sorted (h : n = k + l) (I : Set Circle) (Q : (Fin n → Circle) → ℝ) :=
  fun z => ∑ s : Label n k, sectorTerm h I s Q z

theorem sector_measurable (h : n = k + l) (hI : MeasurableSet I) (s : Label n k)
    (hm : Measurable Q) : Measurable (sectorTerm h I s Q) :=
  (hm.indicator (measurable_cell hI s.val)).comp (align h s).symm.measurable

theorem sector_nonneg (h : n = k + l) (I : Set Circle) (s : Label n k)
    (hn : ∀ x, 0 ≤ Q x) : ∀ z, 0 ≤ sectorTerm h I s Q z :=
  fun _ => Set.indicator_nonneg (fun _ _ => hn _) _

theorem sector_integrable [SigmaFinite ν] (h : n = k + l) (hI : MeasurableSet I)
    (s : Label n k) (hi : Integrable Q (configBase ν n)) :
    Integrable (sectorTerm h I s Q) (blocksBase ν k l) :=
  ((MeasurePreserving.symm _ (align_preserving ν h s)).integrable_comp_emb
    (align h s).symm.measurableEmbedding).mpr (hi.indicator (measurable_cell hI _))
end Thermal.Stability.Rate
