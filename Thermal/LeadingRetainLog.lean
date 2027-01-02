/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingRebase

@[expose] public section

/-!
# Retaining almost all of a density and controlling its relative entropy
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {p x y r : ℝ}

private theorem tail_price (hp : 0 < p) (hr : 0 < r) (hy : 0 < y) {d : ℝ}
    (hd : 0 ≤ d) (h : d ≤ y) :
    d * (log p + 1) ≤ d * log (y / r) + p * r := by
  have a := log_le_sub_one_of_pos (div_pos (mul_pos hp hr) hy)
  rw [log_div (mul_pos hp hr).ne' hy.ne', log_mul hp.ne' hr.ne'] at a
  have b := mul_le_mul_of_nonneg_left h (div_pos (mul_pos hp hr) hy).le
  rw [div_mul_cancel₀ _ hy.ne'] at b
  rw [log_div hy.ne' hr.ne']
  linarith only [b, mul_le_mul_of_nonneg_right a hd]

theorem retain_log (hp : 0 < p) (hq : p < 1) (hx : 0 ≤ x) (hr : 0 < r)
    (h : (1 - p) * x ≤ y) :
    (1 - p) * (x * log (x / r)) + ((1 - p) * log (1 - p)) * x +
      (log p + 1) * (y - (1 - p) * x) ≤ y * log (y / r) + p * r := by
  have ht := sub_pos.mpr hq
  rcases hx.eq_or_lt with h₀ | h₀
  · subst x
    simp only [mul_zero, zero_mul, add_zero, zero_add, sub_zero] at h ⊢
    rcases h.eq_or_lt with a | a
    · rw [← a]
      simpa using mul_nonneg hp.le hr.le
    rw [mul_comm (log p + 1)]
    exact tail_price hp hr a h le_rfl
  have hy := (mul_pos ht h₀).trans_le h
  have a := tail_price hp hr hy (sub_nonneg.mpr h)
    (sub_le_self _ (mul_nonneg ht.le h₀.le))
  have b := log_le_log (mul_pos ht h₀) h
  rw [log_mul ht.ne' h₀.ne'] at b
  rw [log_div hy.ne' hr.ne'] at a
  rw [log_div h₀.ne' hr.ne', log_div hy.ne' hr.ne']
  linarith only [a, mul_le_mul_of_nonneg_left b (mul_pos ht h₀).le]

end Thermal.Stability.Rate.Leading
