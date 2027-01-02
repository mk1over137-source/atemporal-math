/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateDefectScalar

@[expose] public section

/-!
# A free entropy coefficient for the squared chord moment

The two densities have the same mass, which need not be one.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

/-- The unnormalized second chord moment about w. -/
def chordMoment (ν : Measure Circle) (w : Circle) (f : Circle → ℝ) : ℝ :=
  ∫ z, dist z w ^ 2 * f z ∂ν

variable {ν : Measure Circle} {f r : Circle → ℝ} {s : ℝ}

theorem chordMoment_int (w : Circle) (h : Integrable f ν) :
    Integrable (fun z => dist z w ^ 2 * f z) ν :=
  compact_mul_int (by fun_prop) h

theorem chordMoment_nonneg (w : Circle) (d : Profile ν f) : 0 ≤ chordMoment ν w f :=
  integral_nonneg fun z => mul_nonneg (sq_nonneg _) (d.nn z)

theorem moment_tilt [IsFiniteMeasure ν] (w : Circle) (d : Profile ν f) (hr : Continuous r) (hp : ∀ z, 0 < r z)
    (he : (∫ z, f z ∂ν) = ∫ z, r z ∂ν) (hs : 0 < s) :
    chordMoment ν w f ≤ relative ν f r / s + exp (4 * s) * chordMoment ν w r := by
  have hi : Integrable r ν := hr.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ht := relative_integrable d hr hp
  have ht' := chordMoment_int w hi
  have h := integral_mono ((chordMoment_int w d.mass).const_mul s)
    (((ht.add hi).sub d.mass).add (ht'.const_mul (s * exp (4 * s)))) fun z =>
      bounded_tilt (d.nn z) (hp z) hs.le (sq_nonneg _)
        (by have := chordSq_le_one z w; unfold chordSq at this; linarith)
  rw [integral_const_mul, integral_add' ((ht.add hi).sub d.mass) (ht'.const_mul (s * exp (4 * s))),
    integral_sub' (ht.add hi) d.mass, integral_add' ht hi, integral_const_mul, he, add_sub_cancel_right] at h
  rw [← mul_le_mul_iff_right₀ hs, mul_add, mul_div_cancel₀ _ hs.ne', ← mul_assoc]
  exact h
end Thermal.Stability.Rate
