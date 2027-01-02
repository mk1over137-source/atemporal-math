/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateFrameIntegral

@[expose] public section

/-!
# The first moment of a fitted component
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius
open scoped ComplexConjugate

theorem scaled_first {ν : Measure Circle} [ν.IsHaarMeasure] (hν : ν.real Set.univ = 2 * π)
    {a : ℂ} (ha : ‖a‖ < 1) (m : ℕ) :
    (∫ z, (m * poissonP a z) • (z : ℂ) ∂ν) = (m : ℂ) * conj a := by
  have he := poissonP_first hν ha
  rw [integral_law ν (poissonP_continuous ha).measurable (fun z => (poissonP_pos ha z).le)] at he
  simp_rw [mul_smul]
  rw [integral_smul, he, Complex.real_smul, Complex.ofReal_natCast]

theorem component_mean {ν : Measure Circle} [ν.IsHaarMeasure] (hν : ν.real Set.univ = 2 * π)
    {a : ℂ} (ha : ‖a‖ < 1) (m : ℕ) {f : Circle → ℝ} (df : Profile ν f) :
    ‖(∫ z, f z • (z : ℂ) ∂ν) - (m : ℂ) * conj a‖ ≤ ∫ z, |f z - m * poissonP a z| ∂ν := by
  have hr : Profile ν (fun z => m * poissonP a z) :=
    profile_continuous ν (continuous_const.mul (poissonP_continuous ha))
      (fun z => mul_nonneg (Nat.cast_nonneg _) (poissonP_pos ha z).le)
  rw [← scaled_first hν ha]
  exact first_diff df hr
end Thermal.Stability.Rate
