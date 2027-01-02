/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateOccupationMap
public import Thermal.RateOccupationModel
public import Thermal.RateOccupationIdentity
public import Thermal.RateOccupationIntegral

@[expose] public section

/-!
# The measure and interaction after alignment

The product base need only be finite for the configuration statement.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {n k l : ℕ} {ν : Measure Circle} {I : Set Circle}
  {Q : (Fin n → Circle) → ℝ} {u : Circle → ℝ}

variable {f : (Fin k → Circle) → ℝ} {g : (Fin l → Circle) → ℝ} {h : n = k + l}

/-- The probability after aligning the labels of the occupied set. -/
def sortedLaw (ν : Measure Circle) (h : n = k + l) (I : Set Circle) (Q : (Fin n → Circle) → ℝ) :=
  law (blocksBase ν k l) (sorted h I Q)

theorem sorted_pairs [SigmaFinite ν] (h : n = k + l) (hI : MeasurableSet I)
    (d : CircleData ν Q u) (hs : ∀ᵐ x ∂configBase ν n, Q x ≠ 0 → x ∈ countSet n k I) :
    Integrable totalPair (sortedLaw ν h I Q) ∧
      (∫ z, totalPair z ∂sortedLaw ν h I Q) = pairMean ν Q := by
  have hi := (integrable_law (g := pairSum) d.hP d.hp).mpr d.hH
  obtain ⟨ht, he⟩ := sorted_observable h hI (block_of_circle d) hs
    totalPair_measurable (totalPair_align h) hi
  refine ⟨ht, he.trans ?_⟩
  rw [integral_law _ d.hP d.hp]
  rfl

theorem AlignedLaw.pair_budget [IsFiniteMeasure ν] (a : AlignedLaw ν Q (sorted h I Q) f g)
    (hn : 0 < n) (hI : MeasurableSet I) (d : CircleData ν Q u)
    (hs : ∀ᵐ x ∂configBase ν n, Q x ≠ 0 → x ∈ countSet n k I) :
    CircleData ν f (I.indicator u) ∧ CircleData ν g (Iᶜ.indicator u) ∧
      Integrable rawCross (sortedLaw ν h I Q) ∧
      pairMean ν Q = pairMean ν f + pairMean ν g + ∫ z, rawCross z ∂sortedLaw ν h I Q := by
  let _ : IsProbabilityMeasure (sortedLaw ν h I Q) := a.data.prob
  obtain ⟨ht, he⟩ := sorted_pairs h hI d hs
  obtain ⟨hl, hr, hc⟩ := totalPair_parts ht
  obtain ⟨il, el⟩ := projected_pair measurable_fst a.first a.left hl
  obtain ⟨ir, er⟩ := projected_pair measurable_snd a.second a.right hr
  obtain ⟨ll, rr⟩ := a.intensities hI (block_of_circle d) hs
  have hm : intensity ν Q = law ν u := d.hm
  rw [hm, ← law_restrict _ _ hI] at ll
  rw [hm, ← law_restrict _ _ hI.compl] at rr
  have du := profile_of_law hn d
  refine ⟨block_data a.first (du.indicator hI) ll.symm il,
    block_data a.second (du.indicator hI.compl) rr.symm ir, hc, ?_⟩
  rw [← he]
  unfold totalPair
  have hp : Integrable (fun z => pairSum z.1 + pairSum z.2) (sortedLaw ν h I Q) := hl.add hr
  rw [integral_add hp hc, integral_add hl hr]
  exact congrArg (fun r => r + _) (congrArg₂ (· + ·) el er)
end Thermal.Stability.Rate
