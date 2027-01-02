/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEdge

@[expose] public section

/-!
# One coefficient for both sides of the cut

Dominate each profile by the sum of width and opposite density. The
coefficient absorbs the number of labels and an arbitrary multiplier A.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {A d P : ℝ} {a b : ℂ} {z : Circle}

/-- Common comparison constant for the two applications of wrong_side. -/
def comparisonCost (m : ℕ) (A : ℝ) := 24 + A * (1 + (m : ℝ)) * 24

theorem le_comparisonCost (m : ℕ) (hA : 0 ≤ A) : 24 ≤ comparisonCost m A :=
  le_add_of_nonneg_right (by positivity)

theorem comparisonCost_pos (m : ℕ) (hA : 0 ≤ A) : 0 < comparisonCost m A :=
  lt_of_lt_of_le (by norm_num) (le_comparisonCost m hA)

theorem pool_off (m : ℕ) (hA : 0 ≤ A) (hd : 0 ≤ d) (hp : 0 ≤ P)
    (ha : poissonP a z ≤ 24 * (P + d)) (hb : poissonP b z ≤ 24 * (P + d)) :
    A * pool m a b z ≤ comparisonCost m A * (P + d) := by
  rw [pool_eq]
  calc
    _ ≤ A * (24 * (P + d) + m * (24 * (P + d))) :=
      mul_le_mul_of_nonneg_left (add_le_add ha
        (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))) hA
    _ = A * (1 + (m : ℝ)) * 24 * (P + d) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (by positivity)

theorem near_off {u : ℂ} (hu : ‖u‖ < 1) (ha : ‖a‖ < 1)
    (h : ‖pole u a‖ ≤ 1 / 2) (ht : poissonP u z ≤ 6 * d) :
    poissonP a z ≤ 24 * d :=
  (poisson_near_le hu ha h z).trans (by linarith)

end Thermal.Stability.Rate
