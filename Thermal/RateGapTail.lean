/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateIdentity

@[expose] public section

/-!
# Rescaling the three comparison functions
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {γ c : ℝ}

theorem scale_exp_half (γ t : ℝ) :
    scale γ t * exp (t / 2) =
      if γ < 1 / 2 then exp ((1 / 2 - γ) * t) else if γ = 1 / 2 then 1 + t else 1 := by
  have hw : width t * exp (t / 2) = 1 := by
    rw [width, ← exp_add, show -t / 2 + t / 2 = 0 by ring, exp_zero]
  unfold scale
  split
  · rw [← exp_add]
    congr 1
    ring
  split
  · rw [mul_assoc, hw, mul_one]
  exact hw

theorem scale_exp_large (hg : γ ≤ 1 / 2) (hc : 0 < c) (B T : ℝ) :
    ∃ t : ℝ, T ≤ t ∧ B < c * scale γ t * exp (t / 2) := by
  rcases hg.eq_or_lt with he | hl
  · obtain ⟨t, ht⟩ := exists_gt (max T (B / c))
    refine ⟨t, (le_max_left _ _).trans ht.le, ?_⟩
    rw [mul_assoc, scale_exp_half, ite_eq_right (not_lt.mpr he.ge), ite_eq_left he,
      mul_comm c, ← div_lt_iff₀ hc]
    linarith only [(le_max_right _ _).trans_lt ht]
  have hp := sub_pos.mpr hl
  obtain ⟨t, ht⟩ := exists_gt (max T (B / c / (1 / 2 - γ)))
  refine ⟨t, (le_max_left _ _).trans ht.le, ?_⟩
  rw [mul_assoc, scale_exp_half, ite_eq_left hl, mul_comm c, ← div_lt_iff₀ hc]
  have ha := (div_lt_iff₀ hp).mp ((le_max_right _ _).trans_lt ht)
  apply lt_of_lt_of_le _ (add_one_le_exp _)
  linarith only [ha]
end Thermal.Stability.Rate
