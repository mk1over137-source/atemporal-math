/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateFullLower

@[expose] public section

/-!
# Selecting the singleton by a ratio of denominators

The circular chord between two coordinates cancels the common pole factor.
The smaller ratio makes the two terms of the triangle bound comparable.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open scoped ComplexConjugate

variable {a b : ℂ} {z w : Circle}

/-- Compare the two distances to the conjugated poles. -/
def distanceRatio (a b : ℂ) (z : Circle) : ℝ :=
  ‖1 - a * (z : ℂ)‖ / ‖1 - b * (z : ℂ)‖

theorem chord_triangle (a b : ℂ) (z w : Circle) :
    ‖1 - a * conj b‖ * dist z w ≤
      ‖1 - a * (z : ℂ)‖ * ‖1 - b * (w : ℂ)‖ +
        ‖1 - a * (w : ℂ)‖ * ‖1 - b * (z : ℂ)‖ := by
  have h : (1 - a * conj b) * ((z : ℂ) - w) =
      (1 - a * z) * (conj b - w) - (1 - a * w) * (conj b - z) := by ring
  change ‖1 - a * conj b‖ * dist (z : ℂ) w ≤ _
  rw [dist_eq_norm, ← norm_mul, h]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_sub_rev (conj b), norm_sub_rev (conj b),
    Mobius.norm_numerator, Mobius.norm_numerator]

theorem crossFactor_le_two (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (h : distanceRatio a b z ≤ distanceRatio a b w) :
    crossFactor a b z w ≤ 2 := by
  unfold distanceRatio at h
  have ht := (div_le_div_iff₀ (pole_denom hb z) (pole_denom hb w)).mp h
  apply (div_le_iff₀ (mul_pos (pole_denom hb z) (pole_denom ha w))).mpr
  exact (chord_triangle a b z w).trans (by linarith)

end Thermal.Stability.Rate
