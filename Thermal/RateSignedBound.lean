/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSignedMap

@[expose] public section

/-!
# A pointwise error estimate with a free parameter
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem cutSign_error {j : ℕ} (hj : Odd j) {t τ : ℝ} (hl : 3 / 4 ≤ t) (hu : t ≤ 5 / 4)
    (hτ : 0 < τ) (z : Circle) :
    |((z : ℂ) ^ j).re - cutSign t z| ≤ τ + (8 * (j : ℝ) ^ 2 / τ) * axisCost z := by
  rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ hτ]
  nlinarith only [cutSign_sq hj hl hu z,
    sq_nonneg (|((z : ℂ) ^ j).re - cutSign t z| - τ / 2), sq_nonneg τ]
end Thermal.Stability.Rate
