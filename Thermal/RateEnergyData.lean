/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RatePosteriorMain

@[expose] public section

/-!
# Two consequences of a first moment bound
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius
open scoped ComplexConjugate

variable {a b : ℂ} {m : ℕ}

theorem large_group_centre (hm : 2 ≤ m) (ha : ‖a‖ < 1)
    (h : ‖a + m * b‖ ≤ (m + 1 : ℝ) / 4 + 1 / 8) : ‖b‖ ≤ 15 / 16 := by
  have hi := norm_sub_le (a + (m : ℂ) * b) a
  rw [add_sub_cancel_left, norm_mul, Complex.norm_natCast] at hi
  have ht : (2 : ℝ) ≤ m := by exact_mod_cast hm
  apply le_of_mul_le_mul_left _ (by linarith only [ht] : (0 : ℝ) < m)
  linarith only [ht, hi, ha, h]

theorem singleton_denom (ha : ‖a‖ < 1) (h : ‖a + b‖ ≤ 5 / 8) :
    3 / 8 ≤ ‖1 - a * conj b‖ := by
  have he : 1 - a * conj (-a) = (1 - a * conj b) + a * conj (a + b) := by
    rw [map_neg, map_add]
    ring
  have ht := norm_add_le (1 - a * conj b) (a * conj (a + b))
  rw [← he, pole_opposite, norm_mul, Complex.norm_conj] at ht
  have hl := mul_le_of_le_one_left (norm_nonneg (a + b)) ha.le
  linarith only [hl, ht, h, sq_nonneg ‖a‖]
end Thermal.Stability.Rate
