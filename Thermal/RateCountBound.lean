/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCountMass

@[expose] public section

/-!
# Entropy of the two blocks at fixed count

The only price for arbitrary labels is the logarithm of the
number of possible subsets. No symmetry of the density is used.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {n k l : ℕ} {I : Set Circle} {ν : Measure Circle} {Q : (Fin n → Circle) → ℝ}

/-- A density and the two normalized block marginals obtained by alignment. -/
structure AlignedLaw (ν : Measure Circle) (Q : (Fin n → Circle) → ℝ)
    (q : (Fin k → Circle) × (Fin l → Circle) → ℝ)
    (f : (Fin k → Circle) → ℝ) (g : (Fin l → Circle) → ℝ) : Prop where
  data : BlockLaw (blocksBase ν k l) q
  first : BlockLaw (configBase ν k) f
  second : BlockLaw (configBase ν l) g
  left : (law (blocksBase ν k l) q).map Prod.fst = law (configBase ν k) f
  right : (law (blocksBase ν k l) q).map Prod.snd = law (configBase ν l) g
  bound : ent (configBase ν k) f + ent (configBase ν l) g ≤
    ent (configBase ν n) Q + log (n.choose k)

theorem sorted_blocks [IsFiniteMeasure ν] (h : n = k + l) (hI : MeasurableSet I)
    (d : BlockLaw (configBase ν n) Q)
    (hs : ∀ᵐ x ∂configBase ν n, Q x ≠ 0 → x ∈ countSet n k I) :
    ∃ f g, AlignedLaw ν Q (sorted h I Q) f g := by
  obtain ⟨dq, df, dg, hf, hg, hb⟩ := block_projection
    (fun s => sector_measurable h hI s d.meas)
    (fun s => sector_nonneg h I s d.nn) (sector_entropy h hI d) (sorted_one h hI d hs)
  refine ⟨_, _, dq, df, dg, hf, hg, ?_⟩
  rwa [total_sector_entropy h hI d hs, label_card] at hb
end Thermal.Stability.Rate
