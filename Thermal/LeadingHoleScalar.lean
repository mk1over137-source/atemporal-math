/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingFillPrice
public import Thermal.LeadingTrialCaps

@[expose] public section

/-!
# Splitting the relative integral into two assignments

At a point assigned to A the comparison density is A+B. Its square
divided by A is A+B plus an error bounded by a constant times the
unassigned B. The supporting line of the entropy controls the switch
between references without a lower bound on the measured density.
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Hole


variable {A B K F d u : ℝ}

/-- Coefficient when the unassigned profile is at most Kd and the assigned
one is at least Fd. -/
def charge (F K : ℝ) := (1 + K / F) * K

private theorem square_bound (hd : 0 < d) (hF : 0 < F) (hA : F * d ≤ A)
    (hB : 0 ≤ B) (hb : B ≤ K * d) :
    (A + B) ^ 2 / A ≤ A + B + charge F K * d := by
  have ha := (mul_pos hF hd).trans_le hA
  have hr : B / A ≤ K / F := by
    refine (div_le_div_of_nonneg_left hB (mul_pos hF hd) hA).trans ?_
    exact (div_le_div_of_nonneg_right hb (mul_pos hF hd).le).trans_eq
      (mul_div_mul_right K F hd.ne')
  have he : (A + B) ^ 2 / A = A + B + (1 + B / A) * B := by field_simp
  rw [he, charge, mul_assoc (1 + K / F)]
  exact add_le_add le_rfl (mul_le_mul (add_le_add le_rfl hr) hb hB
    ((show 0 ≤ 1 + B / A by positivity).trans (add_le_add le_rfl hr)))

theorem assigned_point (hu : 0 ≤ u) (hd : 0 < d) (hF : 0 < F) (hA : F * d ≤ A)
    (hB : 0 ≤ B) (hb : B ≤ K * d) :
    u * log (u / A) ≤ 2 * (u * log (u / (A + B))) + ((A + B) - u) + charge F K * d := by
  have ha := (mul_pos hF hd).trans_le hA
  have hs := square_bound hd hF hA hB hb
  have hp := add_pos_of_pos_of_nonneg ha hB
  have hq := div_pos (pow_pos hp 2) ha
  rcases hu.eq_or_lt with he | he
  · subst u
    simp only [zero_mul, mul_zero, zero_add, sub_zero]
    exact hq.le.trans hs
  have ht := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hq he)) he.le
  rw [log_div hq.ne' he.ne', log_div (pow_pos hp 2).ne' ha.ne', log_pow,
    mul_sub u (_ / u) 1, mul_div_cancel₀ _ he.ne', mul_one] at ht
  rw [log_div he.ne' ha.ne', log_div he.ne' hp.ne']
  norm_num at ht
  linarith only [ht, hs]

end Thermal.Stability.Rate.Leading.Hole
