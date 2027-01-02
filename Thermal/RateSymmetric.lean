/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSymmetry

@[expose] public section

/-!
# Power moments and angular normalization

The moment for either real pole is twice the same half-turn integral.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Set

variable {ν : Measure Circle} [ν.IsHaarMeasure] {d : ℝ}

/-- Power moment with the small factor supplied by the wrong side. -/
def poleMass (ν : Measure Circle) (d γ : ℝ) (a : ℂ) :=
  d ^ γ * ∫ z, poissonP a z ^ (1 - γ) ∂ν

theorem poleMass_neg (ν : Measure Circle) [ν.IsHaarMeasure] (d γ : ℝ) (a : ℂ) :
    poleMass ν d γ (-a) = poleMass ν d γ a := by
  unfold poleMass
  simp_rw [poissonP_reflect]
  have h := integral_mul_left_eq_self (μ := ν) (fun z => poissonP a z ^ (1 - γ)) (-1)
  simpa only [neg_mul, one_mul] using congrArg (fun v => d ^ γ * v) h

theorem poleMass_arc (hν : ν.real univ = 2 * π) (hd : 0 < d) (hl : d ≤ 1) (γ : ℝ) :
    poleMass ν d γ (south d) =
      2 * ∫ t in (0 : ℝ)..π, polePower d γ (negativeArc t) := by
  have he : poleMass ν d γ (south d) = ∫ z, polePower d γ z ∂ν := by
    unfold poleMass polePower
    rw [integral_const_mul]
  rw [he, ← negativeArc_map hν, integral_map negativeArc_measurable.aemeasurable
    (polePower_continuous hd hl γ).aestronglyMeasurable,
    ← intervalIntegral.integral_of_le two_pi_pos.le]
  exact reflected_integral (polePower_arc_continuous hd hl γ) (polePower_flip hl γ)

end Thermal.Stability.Rate
