/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateGamma

@[expose] public section

/-!
# Reflection about the chosen pole

Two half-turns give identical integrals. The identity uses exact angular
Haar normalization and is valid at both endpoints.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {d : ℝ}

theorem polePower_continuous (hd : 0 < d) (hl : d ≤ 1) (γ : ℝ) :
    Continuous (polePower d γ) := by
  have h := south_interior hd hl
  exact continuous_const.mul ((poissonP_continuous h).rpow_const
    fun z => Or.inl (poissonP_pos h z).ne')

theorem polePower_arc_continuous (hd : 0 < d) (hl : d ≤ 1) (γ : ℝ) :
    Continuous (fun t => polePower d γ (negativeArc t)) :=
  (polePower_continuous hd hl γ).comp (continuous_const.mul Circle.exp.continuous)

theorem polePower_flip (hl : d ≤ 1) (γ t : ℝ) :
    polePower d γ (negativeArc (2 * π - t)) = polePower d γ (negativeArc t) := by
  have h : dist (negativeArc (2 * π - t)) (-1) = dist (negativeArc t) (-1) := by
    rw [negativeArc_chord, negativeArc_chord, show (2 * π - t) / 2 = π - t / 2 by ring, sin_pi_sub]
  simp only [polePower, poissonP, south_kernel hl, h]

theorem reflected_integral {f : ℝ → ℝ} (hf : Continuous f)
    (hr : ∀ t, f (2 * π - t) = f t) :
    (∫ t in (0 : ℝ)..2 * π, f t) = 2 * ∫ t in (0 : ℝ)..π, f t := by
  have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := π) f (2 * π)
  simp_rw [hr, show 2 * π - π = π by ring, sub_zero] at he
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 π) (hf.intervalIntegrable π (2 * π)), ← he, two_mul]

end Thermal.Stability.Rate
