/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateFrameControl

@[expose] public section

/-!
# A pointwise width charge on the missing side
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius

theorem poissonP_floor {a : ℂ} {d : ℝ} (hd : 0 < d) (ha : ‖a‖ = 1 - d) (z : Circle) :
    (2 * π)⁻¹ * (d / 2) ≤ poissonP a z := by
  have hi : ‖a‖ < 1 := ha.trans_lt (sub_lt_self _ hd)
  have hn : 0 < 2 - d := by linarith only [ha, norm_nonneg a]
  have h : ‖1 - a * (z : ℂ)‖ ≤ 2 - d := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, Circle.norm_coe, ha]
    linarith
  have he := denominator hi (Circle.norm_coe z).le
  unfold poissonP K
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr two_pi_pos).le
  calc
    d / 2 ≤ d / (2 - d) := div_le_div_of_nonneg_left hd.le hn (sub_le_self _ hd.le)
    _ = (1 - ‖a‖ ^ 2) / (2 - d) ^ 2 := by
      rw [ha]
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_left (numerator hi).le
      (sq_pos_of_pos (norm_pos_iff.mpr he)) (pow_le_pow_left₀ (norm_nonneg _) h 2)

theorem cutError_floor_at {m : ℕ} {d : ℝ} (hm : 0 < m) (hd : 0 < d) (hd' : d ≤ 1)
    (S : Set Circle) (u : Circle → ℝ) (z : Circle) :
    (2 * π)⁻¹ * (d / 2) ≤ |S.indicator u z - poissonP (-south d) z| +
      |Sᶜ.indicator u z - m * poissonP (south d) z| := by
  by_cases h : z ∈ S
  · have hn : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    have hp := poissonP_pos (south_interior hd hd') z
    refine le_trans ?_ (le_add_of_nonneg_left (abs_nonneg _))
    rw [Set.indicator_of_notMem (show z ∉ Sᶜ from fun hc => hc h), zero_sub, abs_neg,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg m) hp.le)]
    exact (poissonP_floor hd (south_norm hd') z).trans (le_mul_of_one_le_left hp.le hn)
  refine le_trans ?_ (le_add_of_nonneg_right (abs_nonneg _))
  rw [Set.indicator_of_notMem h, zero_sub, abs_neg]
  exact (poissonP_floor (a := -south d) hd (by rw [norm_neg, south_norm hd']) z).trans (le_abs_self _)
end Thermal.Stability.Rate
