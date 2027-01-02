/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCapBound

@[expose] public section

/-!
# Domination at the unit exponent

At exponent one the auxiliary profile disappears. The conditional density of
the remaining group is bounded by a constant times the independent law.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} [ν.IsHaarMeasure]

theorem unit_cap (hν : ν.real Set.univ = 2 * π) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℂ, ‖a‖ < 1 → ‖b‖ < 1 → ∀ x : Fin (m + 1) → Circle,
      ∃ i, weight ν 1 (pool m a b) (fun _ => 1) x ≤ C * independent i a b x := by
  obtain ⟨C, hC, h⟩ := joint_cap m zero_le_one
  have he := branchCoeff_pos m 1
  refine ⟨branchCoeff m 1 * C * 4 ^ m, by positivity, ?_⟩
  intro a b ha hb x
  obtain ⟨i, hi⟩ := select_label ha hb x
  refine ⟨i, ?_⟩
  have hp := independent_pos i ha hb x
  by_cases hx : Function.Injective x
  · rw [weight_factor hν ha hb i zero_le_one hx (fun _ => zero_lt_one)]
    simp only [groupRatio, sub_self, rpow_zero, Finset.prod_const_one, mul_one]
    calc
      _ ≤ branchCoeff m 1 * (C * independent i a b x) * 4 ^ m :=
        mul_le_mul (mul_le_mul_of_nonneg_left (h a b hb ha i x) he.le) hi
          (crossProduct_pos ha hb i 1 hx).le (by positivity)
      _ = _ := by ring
  rw [weight, collision_zero hx, zero_rpow (by norm_num : (2 : ℝ) * 1 ≠ 0), mul_zero, zero_mul]
  positivity

end Thermal.Stability.Rate
