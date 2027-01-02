/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEnergyControl

@[expose] public section

/-!
# Pointwise potential control for the original pool
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem centred_pool_potential {ν : Measure Circle} [ν.IsHaarMeasure] {a b : ℂ} {m : ℕ} {x : ℝ}
    (hν : ν.real Set.univ = 2 * π) (hm : 0 < m) (hx : 0 ≤ x) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (hc : ‖a + m * b‖ ≤ (m + 1 : ℝ) / 4 + 1 / 8)
    (ht : width x ^ 2 / 64 ≤ separation a b) (z : Circle) :
    |circlePotential ν (pool m a b) z| ≤ (m + 1 : ℝ) * (x + log 32768) := by
  have hs := (centred_sizes hm ha hc).1
  obtain ⟨hl, hr⟩ := product_controls_widths ha hb (width_product hs ht)
  rw [pool_potential hν m ha hb]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg, abs_mul, Nat.abs_cast]
  linarith only [pool_log_control hx ha hl z, mul_le_mul_of_nonneg_left
    (pool_log_control hx hb hr z) (Nat.cast_nonneg m)]
end Thermal.Stability.Rate
