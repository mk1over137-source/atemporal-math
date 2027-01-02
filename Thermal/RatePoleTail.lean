/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateScale

@[expose] public section

/-!
# Bound for the opposite pole by a fixed overlap integral

The only dependence on the poles is through the lower endpoint. The
constant in this comparison is uniform through the transition.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {d γ x : ℝ}

theorem arc_power_bound (hd : 0 < d) (hl : d ≤ 1 / 2) (hγ : 0 ≤ γ) (hg : γ ≤ 1) :
    (∫ t in (0 : ℝ)..π, polePower d γ (negativeArc t)) ≤
      32 * d * ∫ t in d..(5 : ℝ), t ^ (2 * γ - 2) := by
  have h1 : d ≤ 1 := by linarith
  calc
    _ ≤ ∫ t in (0 : ℝ)..π, 32 * d * (d + t) ^ (2 * γ - 2) :=
      intervalIntegral.integral_mono_on pi_pos.le
        ((polePower_arc_continuous hd h1 γ).intervalIntegrable _ _)
        ((shifted_integrable hd γ).const_mul _) fun t ht => polePower_le hd hl hγ hg ht.1 ht.2
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (widen_interval hd h1 γ) (by positivity)

theorem pole_overlap (hν : ν.real Set.univ = 2 * π) (hl : width x ≤ 1 / 2)
    (hγ : 0 ≤ γ) (hg : γ ≤ 1) :
    poleMass ν (width x) γ (south (width x)) ≤ 64 * overlap γ 1 5 x := by
  have hd : 0 < width x := exp_pos _
  rw [poleMass_arc hν hd (by linarith), overlap, one_mul]
  exact (mul_le_mul_of_nonneg_left (arc_power_bound hd hl hγ hg) two_pos.le).trans_eq (by ring)

end Thermal.Stability.Rate
