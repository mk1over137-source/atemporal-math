/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RatePotentialIdentity

@[expose] public section

/-!
# Remove the additive constant by the zero angular mean

In a new common frame the oscillation bound suffices. The cost
of recovering the absolute value is at most a factor of two.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius

variable {ν : Measure Circle} [ν.IsHaarMeasure] {u v : Circle → ℝ} {a : ℂ} {B : ℝ}

theorem remove_constant {k : ℝ} (hν : 0 < ν.real Set.univ)
    (hi : Integrable u ν) (hz : (∫ x, u x ∂ν) = 0)
    (h : ∀ᵐ x ∂ν, |u x - k| ≤ B) :
    ∀ᵐ x ∂ν, |u x| ≤ 2 * B := by
  have hi' : |∫ x, u x - k ∂ν| ≤ ∫ _ : Circle, B ∂ν := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (integrable_const B)
      (h.mono fun x hx => (Real.norm_eq_abs _).trans_le hx)
  rw [integral_sub hi (integrable_const _), hz, zero_sub, abs_neg, integral_const,
    integral_const, smul_eq_mul, smul_eq_mul, abs_mul, abs_of_pos hν] at hi'
  have hk : |k| ≤ B := le_of_mul_le_mul_left hi' hν
  filter_upwards [h] with x hx
  have hu := abs_add_le (u x - k) k
  rw [sub_add_cancel] at hu
  linarith only [hu, hk, hx]

theorem signed_transfer (hν : 0 < ν.real Set.univ) (ha : ‖a‖ < 1)
    (d : Profile ν u) (e : Profile ν v) (hm : (∫ y, u y ∂ν) = ∫ y, v y ∂ν)
    (h : ∀ᵐ z ∂ν, |circlePotential ν (movedDensity ha u) z -
      circlePotential ν (movedDensity ha v) z| ≤ B) :
    ∀ᵐ x ∂ν, |circlePotential ν u x - circlePotential ν v x| ≤ 2 * B := by
  obtain ⟨k, hk⟩ := signed_moved ha d e hm
  obtain ⟨hi, hz, -⟩ := Cutoff.potential_mean d.meas d.mass
  obtain ⟨hj, hw, -⟩ := Cutoff.potential_mean e.meas e.mass
  refine remove_constant (k := k) hν (hi.sub' hj) ?_ ?_
  · rw [integral_sub hi hj, hz, hw, sub_zero]
  filter_upwards [hk, ae_shift ha h] with x he hx
  rwa [he] at hx

end Thermal.Stability.Rate
