/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateDefectIntegral

@[expose] public section

/-!
# Exact chord moments and comparison of displaced parameters

This step uses only the old reference and a pointwise comparison.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open scoped ComplexConjugate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {a b : ℂ}

theorem chordMoment_scale (ν : Measure Circle) (w : Circle) (M : ℝ) (f : Circle → ℝ) :
    chordMoment ν w (fun z => M * f z) = M * chordMoment ν w f := by
  unfold chordMoment
  simp_rw [mul_left_comm (dist _ w ^ 2) M, integral_const_mul]

theorem poisson_moment (hν : ν.real Set.univ = 2 * π) (ha : ‖a‖ < 1) (w : Circle) :
    chordMoment ν w (poissonP a) = 2 - 2 * (conj a * conj (w : ℂ)).re := by
  have h := poissonP_square hν ha w
  rw [integral_law ν (poissonP_continuous ha).measurable
    (fun z => (poissonP_pos ha z).le)] at h
  unfold chordMoment
  simp only [smul_eq_mul, mul_comm (poissonP a _)] at h
  exact h

theorem near_moment (ν : Measure Circle) [IsFiniteMeasure ν]
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (h : ‖pole a b‖ ≤ 1 / 2) (w : Circle) :
    chordMoment ν w (poissonP b) ≤ 4 * chordMoment ν w (poissonP a) := by
  unfold chordMoment
  rw [← integral_const_mul]
  refine integral_mono (chordMoment_int w (poissonP_int hb))
    ((chordMoment_int w (poissonP_int ha)).const_mul _) ?_
  intro z
  dsimp only
  rw [mul_left_comm (4 : ℝ)]
  exact mul_le_mul_of_nonneg_left (poisson_near_le ha hb h z) (sq_nonneg _)
end Thermal.Stability.Rate
