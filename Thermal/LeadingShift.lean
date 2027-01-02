/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingPositive

@[expose] public section

/-!
# Comparing two log widths uniformly across the transition
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

/-- The increasing factor in a difference of exponentials grows at most
in proportion to the log width. No inverse power of the difference
between the exponents is required. -/
private theorem factor_slope {d x u : ℝ} (hx : 0 < x) (hu : 0 ≤ u) :
    x * (1 - exp (-d * (x + u))) ≤ (x + u) * (1 - exp (-d * x)) := by
  have he := mul_le_mul_of_nonneg_right (add_one_le_exp (d * x)) (exp_pos (-d * x)).le
  rw [← exp_add, show d * x + -d * x = 0 by ring, exp_zero] at he
  have h₁ := mul_le_mul_of_nonneg_left he hu
  have h₂ := mul_le_mul_of_nonneg_left (add_one_le_exp (-d * u))
    (mul_nonneg hx.le (exp_pos (-d * x)).le)
  rw [mul_add, exp_add]
  linarith only [h₁, h₂]

/-- For a nonnegative shift the growth of the remaining factor is
absorbed by the exponential decay once a times x is at least one. -/
private theorem shift_product {a x u p q : ℝ} (hx : 0 < x) (hu : 0 ≤ u)
    (ha : 1 ≤ a * x) (hb : a ≤ 1 / 2) (hp : 0 ≤ p) (hm : p ≤ q)
    (hs : x * q ≤ (x + u) * p) :
    exp (-a * (x + u)) * q ≤ exp (-a * x) * p ∧
    exp (-a * x) * p ≤ exp (u / 2) * (exp (-a * (x + u)) * q) := by
  constructor
  · have hg : q ≤ exp (a * u) * p := by
      apply le_of_mul_le_mul_left _ hx
      have h : x + u ≤ x * exp (a * u) := by
        nlinarith only [mul_le_mul_of_nonneg_right ha hu,
          mul_le_mul_of_nonneg_left (add_one_le_exp (a * u)) hx.le]
      exact hs.trans ((mul_le_mul_of_nonneg_right h hp).trans_eq (mul_assoc _ _ _))
    apply (mul_le_mul_of_nonneg_left hg (exp_pos _).le).trans
    rw [← mul_assoc, ← exp_add, show -a * (x + u) + a * u = -a * x by ring]
  · rw [← mul_assoc, ← exp_add]
    exact mul_le_mul (exp_le_exp.mpr (by nlinarith)) hm hp (exp_pos _).le

private theorem shift_diff {a b x u : ℝ} (hx : 0 < x) (hu : 0 ≤ u)
    (ha : 1 ≤ a * x) (hb : a ≤ 1 / 2) (hab : a ≤ b) :
    exp (-a * (x + u)) - exp (-b * (x + u)) ≤ exp (-a * x) - exp (-b * x) ∧
    exp (-a * x) - exp (-b * x) ≤
      exp (u / 2) * (exp (-a * (x + u)) - exp (-b * (x + u))) := by
  have hf (z : ℝ) : exp (-a * z) - exp (-b * z) =
      exp (-a * z) * (1 - exp (-(b - a) * z)) := by
    rw [mul_sub, mul_one, ← exp_add, show -a * z + -(b - a) * z = -b * z by ring]
  rw [hf (x + u), hf x]
  refine shift_product hx hu ha hb ?_ ?_ (factor_slope hx hu)
  · rw [sub_nonneg, exp_le_one_iff]
    nlinarith
  · exact sub_le_sub_left (exp_le_exp.mpr (by nlinarith)) _

private theorem scale_shift {C s t r : ℝ} (hc : 0 ≤ C)
    (h : t ≤ s ∧ s ≤ r * t) : C * t ≤ C * s ∧ C * s ≤ r * (C * t) :=
  ⟨mul_le_mul_of_nonneg_left h.1 hc,
    (mul_le_mul_of_nonneg_left h.2 hc).trans_eq (mul_left_comm C r t)⟩

/-- Two-sided translation control, with no constant depending on the
distance to the transition. The two restrictions on x are equivalent
to x being at least the inverse of the slower exponent. -/
theorem profile_shift {n : ℕ} {γ x y : ℝ} (hn : 2 ≤ n) (hg : γ < 1)
    (hx : 2 ≤ x) (hγx : 1 ≤ γ * x) (hy : x ≤ y) :
    profile n γ y ≤ profile n γ x ∧
      profile n γ x ≤ exp ((y - x) / 2) * profile n γ y := by
  obtain ⟨u, hu, rfl⟩ := exists_nonneg_add_of_le hy
  have hx' : 0 < x := by linarith
  have hγ : 0 ≤ γ := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ γ * x) hx'
  have hxh : 1 ≤ 1 / 2 * x := by linarith
  rw [add_sub_cancel_left]
  unfold profile width
  split_ifs with hs he
  · have hc := add_pos (missing_pos hn hγ hs) (extra_pos hn hγ hs)
    convert scale_shift hc.le (shift_diff hx' hu hγx hs.le hs.le) using 2 <;> ring_nf
  · have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hm : 0 < (n : ℝ) - 1 := by linarith
    have hc := div_pos (sqrt_pos_of_pos hm) pi_pos
    have hh := shift_product hx' hu hxh le_rfl hx'.le
      (le_add_of_nonneg_right hu) (mul_comm x (x + u)).le
    convert scale_shift hc.le hh using 2 <;> ring_nf
  · have h := lt_of_le_of_ne (not_lt.mp hs) (Ne.symm he)
    have hc := belt_pos hn h hg
    convert scale_shift hc.le (shift_diff hx' hu hxh le_rfl h.le) using 2 <;> ring_nf

end Thermal.Stability.Rate.Leading
