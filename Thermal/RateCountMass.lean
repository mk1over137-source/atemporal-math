/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCountTransfer

@[expose] public section

/-!
# The total label entropy before merging sectors

Require exact count on the nonzero part of the original density
almost everywhere. Sector masses may vanish.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {n k l : ℕ} {I : Set Circle} {ν : Measure Circle} {Q : (Fin n → Circle) → ℝ}

variable [SigmaFinite ν]

theorem sorted_one (h : n = k + l) (hI : MeasurableSet I) (d : BlockLaw (configBase ν n) Q)
    (hs : ∀ᵐ x ∂configBase ν n, Q x ≠ 0 → x ∈ countSet n k I) :
    (∫ z, sorted h I Q z ∂blocksBase ν k l) = 1 := by
  unfold sorted
  rw [integral_finsetSum _ (fun s _ => sector_integrable h hI s d.integrable),
    sum_sector_integral h hI d.integrable hs, d.one]

theorem sector_entropy (h : n = k + l) (hI : MeasurableSet I)
    (d : BlockLaw (configBase ν n) Q) (s : Label n k) :
    Integrable (fun z => sectorTerm h I s Q z * log (sectorTerm h I s Q z)) (blocksBase ν k l) := by
  rw [sector_comp h I s Q (φ := fun t => t * log t) (by simp)]
  exact sector_integrable h hI _ d.ent

theorem total_sector_entropy (h : n = k + l) (hI : MeasurableSet I)
    (d : BlockLaw (configBase ν n) Q)
    (hs : ∀ᵐ x ∂configBase ν n, Q x ≠ 0 → x ∈ countSet n k I) :
    (∑ s : Label n k, ent (blocksBase ν k l) (sectorTerm h I s Q)) = ent (configBase ν n) Q := by
  unfold ent
  simp_rw [sector_comp h I _ Q (φ := fun t => t * log t) (by simp)]
  refine sum_sector_integral h hI d.ent ?_
  filter_upwards [hs] with x hx
  exact fun he => hx (left_ne_zero_of_mul he)
end Thermal.Stability.Rate
