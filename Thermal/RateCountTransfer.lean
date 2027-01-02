/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCountLaw

@[expose] public section

/-!
# Sector sums for mass and nonlinear integrands

Functions that vanish at zero commute with sector restriction.
Integrating the aligned sum then reconstructs the original integral.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {n k l : ℕ} {I : Set Circle} {ν : Measure Circle} {Q : (Fin n → Circle) → ℝ}

theorem sector_comp (h : n = k + l) (I : Set Circle) (s : Label n k)
    (Q : (Fin n → Circle) → ℝ) {φ : ℝ → ℝ} (hφ : φ 0 = 0) :
    (fun z => φ (sectorTerm h I s Q z)) = sectorTerm h I s (fun x => φ (Q x)) := by
  funext z
  simp only [sectorTerm, Function.comp_apply, Set.indicator]
  split <;> simp [hφ]

theorem sector_integral (ν : Measure Circle) [SigmaFinite ν] (h : n = k + l)
    (I : Set Circle) (s : Label n k) (Q : (Fin n → Circle) → ℝ) :
    (∫ z, sectorTerm h I s Q z ∂blocksBase ν k l) =
      ∫ x, (cell I s.val).indicator Q x ∂configBase ν n :=
  (MeasurePreserving.symm _ (align_preserving ν h s)).integral_comp' _

theorem sum_sector_integral [SigmaFinite ν] (h : n = k + l) (hI : MeasurableSet I)
    (hi : Integrable Q (configBase ν n))
    (hs : ∀ᵐ x ∂configBase ν n, Q x ≠ 0 → x ∈ countSet n k I) :
    (∑ s : Label n k, ∫ z, sectorTerm h I s Q z ∂blocksBase ν k l) =
      ∫ x, Q x ∂configBase ν n := by
  simp_rw [sector_integral]
  exact sum_cell_integral hI hi hs
end Thermal.Stability.Rate
