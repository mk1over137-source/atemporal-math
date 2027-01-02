/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEnergyModel

@[expose] public section

/-!
# Sharp logarithmic slope in the reference energy
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius
open scoped ComplexConjugate

theorem centred_pool_energy {ν : Measure Circle} [ν.IsHaarMeasure] {a b : ℂ} {m : ℕ} {x : ℝ}
    (hν : ν.real Set.univ = 2 * π) (hm : 0 < m) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (hc : ‖a + m * b‖ ≤ (m + 1 : ℝ) / 4 + 1 / 8)
    (ht : width x ^ 2 / 64 ≤ separation a b) :
    pairing ν (pool m a b) (pool m a b) ≤ x + poolLoss m := by
  obtain ⟨hs, hy⟩ := centred_sizes hm ha hc
  have hi := width_log_lower (by norm_num) (width_product hs ht)
  rw [log_mul (numerator ha).ne' (numerator hb).ne'] at hi
  have hl := log_le_log (by norm_num) hs
  rw [log_div one_ne_zero (by norm_num), log_one] at hl
  rw [pool_energy hν m ha hb, poolLoss]
  linarith only [hi, extra_width hm hy, mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg m)]
end Thermal.Stability.Rate
