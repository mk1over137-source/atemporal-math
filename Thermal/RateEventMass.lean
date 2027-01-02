/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEventIntegral

@[expose] public section

/-!
# The moments of the nominal pool
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

/-- Distance to the two nominal Poisson intensities before restriction. -/
def poolError (ν : Measure Circle) (m : ℕ) (d : ℝ) (ρ : Circle → ℝ) :=
  ∫ z, |ρ z - pool m (-south d) (south d) z| ∂ν

theorem nominal_moments {ν : Measure Circle} [ν.IsHaarMeasure] (m : ℕ) {d : ℝ}
    (hν : ν.real Set.univ = 2 * π) (hd : 0 < d) (hd' : d ≤ 1) :
    chordMoment ν 1 (poissonP (-south d)) +
      chordMoment ν (-1) (fun z => m * poissonP (south d) z) = 2 * (m + 1 : ℝ) * d := by
  obtain ⟨hl, hr⟩ := reference_moments hν hd hd'
  unfold chordMoment at *
  simp_rw [mul_left_comm (dist _ _ ^ 2) (m : ℝ)]
  rw [integral_const_mul, hl, hr]
  ring
end Thermal.Stability.Rate
