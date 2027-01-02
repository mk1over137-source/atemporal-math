/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RatePosteriorEstimate

@[expose] public section

/-!
# First split error and the cost of a new cut
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

/-- Error from a first split, with a specified singleton side. -/
def splitError (ν : Measure Circle) (m : ℕ) (d : ℝ) (S : Set Circle) (u : Circle → ℝ) :=
  (∫ z, |S.indicator u z - poissonP (-south d) z| ∂ν) +
    ∫ z, |Sᶜ.indicator u z - m * poissonP (south d) z| ∂ν

theorem splitError_nonneg (ν : Measure Circle) (m : ℕ) (d : ℝ) (S : Set Circle) (u : Circle → ℝ) :
    0 ≤ splitError ν m d S u :=
  add_nonneg (integral_nonneg fun _ => abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _)

theorem first_switch {ν : Measure Circle} [ν.IsHaarMeasure] (m : ℕ) {d t : ℝ}
    {S : Set Circle} {u : Circle → ℝ} (hν : ν.real Set.univ = 2 * π)
    (hd : 0 < d) (hd' : d ≤ 1) (ht : 3 / 4 ≤ t) (ht' : t ≤ 5 / 4)
    (hS : MeasurableSet S) (hu : Integrable u ν) :
    let I := Metric.ball (1 : Circle) t
    (∫ z in (S \ I) ∪ (I \ S), u z ∂ν) ≤ splitError ν m d S u + 4 * (m + 1 : ℝ) * d := by
  have hb := south_interior hd hd'
  have ha : ‖-south d‖ < 1 := by rwa [norm_neg]
  have hi := switch_integral ht ht' hS hu (poissonP_int ha) ((poissonP_int hb).const_mul (m : ℝ))
    (fun z => (poissonP_pos ha z).le)
    (fun z => mul_nonneg (Nat.cast_nonneg m) (poissonP_pos hb z).le)
  dsimp only at hi
  rw [nominal_moments m hν hd hd',
    show 2 * (2 * (m + 1 : ℝ) * d) = 4 * (m + 1 : ℝ) * d by ring] at hi
  exact hi
end Thermal.Stability.Rate
