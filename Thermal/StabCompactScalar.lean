/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.StabTangentKL

@[expose] public section

/-!
# Entropy controls a truncated logarithmic singularity

A small entry is controlled quadratically by its Hellinger distance. For
a large entry we apply the entropy dual bound to the other variable.
-/

open MeasureTheory Real Set Filter Topology

noncomputable section

namespace Thermal.Stability.Cutoff

open Poisson

variable {a b c r d : ℝ}

/-- Entropy density relative to the constant density of mass per angle c. -/
def phi (c a : ℝ) : ℝ := a * log (a / c) - a + c

theorem phi_nonneg (ha : 0 ≤ a) (hc : 0 < c) : 0 ≤ phi c a :=
  (sq_nonneg _).trans (sqrt_gap_le ha hc)

private theorem low (ha : 0 ≤ a) (hc : 0 < c) (hl : a ≤ 4 * c) :
    |a - c|^2 ≤ 10 * c * phi c a := by
  have h : (√a + √c)^2 ≤ 10 * c := by
    nlinarith only [sq_nonneg (√a - √c), sq_sqrt ha, sq_sqrt hc.le, hl]
  rw [sq_abs, ← sq_sqrt ha, ← sq_sqrt hc.le, sq_sub_sq, mul_pow]
  rw [sq_sqrt hc.le, sq_sqrt ha]
  exact mul_le_mul h (sqrt_gap_le ha hc) (sq_nonneg _) (by positivity)

private theorem high (ha : 0 ≤ a) (hc : 0 < c) (hh : 4 * c ≤ a) :
    a ≤ 4 * phi c a := by
  have h : 2 * √c ≤ √a := by
    nlinarith only [sq_sqrt ha, sq_sqrt hc.le, hh, sqrt_nonneg a, sqrt_nonneg c]
  unfold phi
  nlinarith only [sqrt_gap_le ha hc, mul_nonneg (sqrt_nonneg a) (sub_nonneg.mpr h),
    sq_nonneg (√a - 2 * √c), sq_sqrt ha]

private theorem young (hb : 0 ≤ b) (hc : 0 < c) (L : ℝ) :
    b * L ≤ 2 * phi c b + 2 * c * exp (L / 2) := by
  rcases hb.eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact add_nonneg (by linarith [phi_nonneg (le_refl 0) hc]) (by positivity)
  have he := add_one_le_exp (L / 2 - log (b / c))
  rw [exp_sub, exp_log (div_pos h hc), div_div_eq_mul_div, le_div_iff₀ h] at he
  unfold phi
  linarith only [he, hc]

private theorem low_pair (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (h1 : a ≤ 4 * c) (h2 : b ≤ 4 * c) {L : ℝ} (hL : 0 ≤ L) :
    |a - c| * |b - c| * L ≤ (phi c a + phi c b) * (16 * c * exp (L / 2)) := by
  have he : L ≤ 2 * exp (L / 2) := by linarith [add_one_le_exp (L / 2)]
  have hl : |a - c| * |b - c| ≤ 8 * c * (phi c a + phi c b) := by
    nlinarith only [sq_nonneg (|a-c| - |b-c|), low ha hc h1, low hb hc h2,
      mul_nonneg hc.le (phi_nonneg ha hc), mul_nonneg hc.le (phi_nonneg hb hc)]
  apply (mul_le_mul hl he hL
    (mul_nonneg (by positivity) (add_nonneg (phi_nonneg ha hc) (phi_nonneg hb hc)))).trans
  exact le_of_eq (by ring)

private theorem high_pair (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (hh : 4 * c ≤ a) {L : ℝ} (hL : 0 ≤ L) :
    |a - c| * |b - c| * L ≤ phi c a * (16 * c * exp (L / 2)) + phi c b * (2 * a) := by
  have he : L ≤ 2 * exp (L / 2) := by linarith [add_one_le_exp (L / 2)]
  have h : |b - c| * L ≤ 2 * phi c b + 4 * c * exp (L / 2) := by
    apply (mul_le_mul_of_nonneg_right
      (show |b - c| ≤ b + c by rw [abs_le]; constructor <;> linarith) hL).trans
    linarith only [young hb hc L, mul_le_mul_of_nonneg_left he hc.le]
  rw [mul_assoc]
  refine (mul_le_mul (show |a-c| ≤ a by rw [abs_le]; constructor <;> linarith) h
    (by positivity) ha).trans ?_
  linarith only [mul_le_mul_of_nonneg_right (high ha hc hh)
    (show 0 ≤ 4 * c * exp (L / 2) by positivity)]

private theorem pair (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) {L : ℝ} (hL : 0 ≤ L) :
    |a - c| * |b - c| * L ≤
      phi c a * (16 * c * exp (L / 2) + 2 * b) +
      phi c b * (16 * c * exp (L / 2) + 2 * a) := by
  have ha' := phi_nonneg ha hc
  have hb' := phi_nonneg hb hc
  rcases le_total (4 * c) a with h | h
  · have hy := high_pair ha hb hc h hL
    linarith only [hy, mul_nonneg ha' hb, mul_nonneg hb'
      (show 0 ≤ 16 * c * exp (L / 2) by positivity)]
  rcases le_total (4 * c) b with g | g
  · have hy := high_pair hb ha hc g hL
    linarith only [hy, mul_nonneg hb' ha, mul_nonneg ha'
      (show 0 ≤ 16 * c * exp (L / 2) by positivity)]
  · linarith only [low_pair ha hb hc h g hL, mul_nonneg ha' hb, mul_nonneg hb' ha]

/-- One orientation of the integrable majorant. Only the term containing the
local density needs restriction to the short arc. -/
def cover (c r a b d : ℝ) :=
  phi c a * (16 * c * √r * d ^ (-(1 / 2 : ℝ)) + 2 * (if d < r then b else 0))

theorem cover_nonneg (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    0 ≤ cover c r a b d := by
  unfold cover
  exact mul_nonneg (phi_nonneg ha hc) (add_nonneg (by positivity)
    (mul_nonneg zero_le_two (ite_nonneg hb le_rfl)))

theorem log_split (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 < d) :
    |a - c| * |b - c| * |(-log d) - (-log (max r d))| ≤
      cover c r a b d + cover c r b a d := by
  rcases le_or_gt r d with h | h
  · rw [max_eq_right h, sub_self, abs_zero, mul_zero]
    exact add_nonneg (cover_nonneg hc ha hb hd.le) (cover_nonneg hc hb ha hd.le)
  have hr := hd.trans h
  have hl : 0 ≤ log r - log d := sub_nonneg.mpr (log_le_log hd h.le)
  have he : exp ((log r - log d) / 2) = √r * d ^ (-(1 / 2 : ℝ)) := by
    rw [sqrt_eq_rpow, Real.rpow_def_of_pos hr, Real.rpow_def_of_pos hd, ← exp_add]
    congr 1
    ring
  rw [max_eq_left h.le, neg_sub_neg, abs_of_nonneg hl, cover, cover, ite_eq_left h, ite_eq_left h]
  have hp := pair ha hb hc hl
  rw [he, ← mul_assoc (16 * c)] at hp
  exact hp

end Thermal.Stability.Cutoff
