/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSequence

@[expose] public section

/-!
# A telescoping majorant with explicit surplus
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

/-- Partial sums of the majorant. -/
def eulerCap (i : ℕ) (x : ℝ) : ℝ :=
  i * (i + 1 : ℝ) / ((x + i) * (x + (i + 1 : ℝ)))

/-- Surplus from the first summand. -/
def eulerMargin (x : ℝ) : ℝ := 2 / ((x + 1) ^ 3 * (x + 2))

theorem eulerCap_step (i : ℕ) {x : ℝ} (hx : 0 < x) :
    eulerCap (i + 1) x - eulerCap i x =
      eulerSlope i x + 2 * x * (i + 1 : ℝ) /
        ((x + i) * (x + (i + 1 : ℝ)) ^ 3 * (x + (i + 1 : ℝ) + 1)) := by
  unfold eulerCap eulerSlope
  rw [Nat.cast_succ, ← add_assoc x (i + 1 : ℝ) 1]
  field_simp
  ring

theorem eulerCap_one {x : ℝ} (hx : 0 < x) :
    eulerCap 1 x = eulerSlope 0 x + eulerMargin x := by
  unfold eulerCap eulerSlope eulerMargin
  norm_num
  field_simp
  ring

theorem eulerCap_le (i : ℕ) {x : ℝ} (hx : 0 < x) : eulerCap i x ≤ 1 := by
  unfold eulerCap
  rw [div_le_iff₀ (by positivity), one_mul]
  exact mul_le_mul (le_add_of_nonneg_left hx.le) (le_add_of_nonneg_left hx.le)
    (by positivity) (by positivity)
end Thermal.Stability.Rate
