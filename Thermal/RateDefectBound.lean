/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateDefectMoment

@[expose] public section

/-!
# Cost of the fitted references near opposite ends

The exact moments are 2d in both original groups.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {d : ℝ} {a b : ℂ}

theorem reference_moments (hν : ν.real Set.univ = 2 * π) (hd : 0 < d) (hg : d ≤ 1) :
    chordMoment ν 1 (poissonP (-south d)) = 2 * d ∧
    chordMoment ν (-1) (poissonP (south d)) = 2 * d := by
  have hs := south_interior hd hg
  have hn : ‖-south d‖ < 1 := by rwa [norm_neg]
  rw [poisson_moment hν hn, poisson_moment hν hs]
  simp only [south, Circle.coe_neg, Circle.coe_one, map_neg, map_one, mul_neg, mul_one,
    Complex.neg_re, Complex.conj_re, Complex.ofReal_re]
  constructor <;> ring

theorem fitted_moments (hν : ν.real Set.univ = 2 * π) (hd : 0 < d) (hg : d ≤ 1)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (h₁ : ‖pole (-south d) a‖ ≤ 1 / 2)
    (h₂ : ‖pole (south d) b‖ ≤ 1 / 2) :
    chordMoment ν 1 (poissonP a) ≤ 8 * d ∧ chordMoment ν (-1) (poissonP b) ≤ 8 * d := by
  have hs := south_interior hd hg
  have hn : ‖-south d‖ < 1 := by rwa [norm_neg]
  obtain ⟨hr, hl⟩ := reference_moments hν hd hg
  exact ⟨(near_moment ν hn ha h₁ 1).trans (by rw [hr]; linarith),
    (near_moment ν hs hb h₂ (-1)).trans (by rw [hl]; linarith)⟩
end Thermal.Stability.Rate
