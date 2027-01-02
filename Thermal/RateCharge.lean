/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateMain

@[expose] public section

/-!
# Paying for the excess over a reference density

The nonnegative entropy integrand, with the mass correction retained,
covers even a very large likelihood ratio.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {x y : ℝ}

theorem exp_excess (hx : 0 ≤ x) (hy : 0 < y) :
    x ≤ exp 2 * y + (x * log (x / y) - x + y) := by
  rcases le_or_gt x (exp 2 * y) with h | h
  · exact le_add_of_le_of_nonneg h ((sq_nonneg _).trans (sqrt_gap_le hx hy))
  have ht : 2 ≤ log (x / y) := by
    rw [← log_exp 2]
    exact log_le_log (exp_pos _) ((le_div_iff₀ hy).mpr h.le)
  linarith only [mul_le_mul_of_nonneg_left ht hx, mul_pos (exp_pos 2) hy, hy]

theorem excess_ae {ν : Measure Circle} {ρ u σ : Circle → ℝ} {p : ℝ}
    (a : Profile ν u) (hs : ∀ z, 0 < σ z) (hp : 0 ≤ p)
    (h : ∀ᵐ z ∂ν, (1 - p) * u z ≤ ρ z) :
    ∀ᵐ z ∂ν, 0 ≤ (ρ z - (1 - p) * u z) + (u z * log (u z / σ z) - u z + σ z) ∧
      ρ z ≤ exp 2 * σ z +
        ((ρ z - (1 - p) * u z) + (u z * log (u z / σ z) - u z + σ z)) := by
  filter_upwards [h] with z hz
  exact ⟨add_nonneg (sub_nonneg.mpr hz) ((sq_nonneg _).trans (sqrt_gap_le (a.nn z) (hs z))),
    by linarith only [exp_excess (a.nn z) (hs z), mul_nonneg hp (a.nn z)]⟩

end Thermal.Stability.Rate
