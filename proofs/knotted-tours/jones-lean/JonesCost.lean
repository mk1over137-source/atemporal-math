/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed the Lean proof for the Hamiltonian knots manuscript.
-/
import JonesDecay
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The conditional cost at the numerical parameters of Section 15

The sparse count and the regular term both admit the same exponential bound.
This file allows for every power of two lost when taking successive square roots.
-/

open Real

noncomputable section

namespace JonesBounds

private theorem floor_log_bounds {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ (⌊x⌋₊ : ℝ) ∧ log x - 1 ≤ log ⌊x⌋₊ ∧ log ⌊x⌋₊ ≤ log x := by
  have h : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff x).mpr hx
  have hpos : 0 < (⌊x⌋₊ : ℝ) := by linarith
  refine ⟨h, ?_, log_le_log hpos (Nat.floor_le (by linarith))⟩
  have hle : x ≤ 2 * (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
  have hh := log_le_log (by linarith) hle
  rw [log_mul (by norm_num) hpos.ne'] at hh
  linarith [log_two_lt_d9]

private theorem log_scale_le {L : ℝ} (hL : 80000 ≤ L) : log (100 * L) ≤ L / 100 := by
  rw [log_le_iff_le_exp (by linarith),
    show L / 100 = (3 : ℕ) * (L / 300) by norm_num; ring, exp_natCast_mul]
  have h : L / 300 ≤ exp (L / 300) := by linarith [add_one_le_exp (L / 300)]
  refine le_trans ?_ (pow_le_pow_left₀ (by linarith) h 3)
  have hh : 2700000000 ≤ L ^ 2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ L by linarith)]

private theorem sparse_count_log {L : ℝ} {R s : ℕ}
    (hL : 80000 ≤ L) (hr : L / 20 - 1 ≤ log R)
    (hs : s = ⌊(R : ℝ) / (100 * L)⌋₊) :
    0 < (s : ℝ) ∧ L / 25 - 2 ≤ log s ∧ (s : ℝ) * L ≤ R / 100 := by
  subst s
  have h0 : 0 < (R : ℝ) := by
    by_contra! h
    have h' : (R : ℝ) = 0 := le_antisymm h (by positivity)
    rw [h', log_zero] at hr
    linarith
  have h1 : 0 < 100 * L := by linarith
  have hlow : L / 25 - 1 ≤ log ((R : ℝ) / (100 * L)) := by
    rw [log_div h0.ne' h1.ne']
    linarith [log_scale_le hL]
  have hx := (log_nonneg_iff (div_pos h0 h1)).mp (by linarith)
  obtain ⟨h, h', _⟩ := floor_log_bounds hx
  have hle := (le_div_iff₀ h1).mp (Nat.floor_le (div_pos h0 h1).le)
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem sparse_term_le {L : ℝ} {m R s : ℕ}
    (hL : 80000 ≤ L) (hm : (m : ℝ) ≤ L / 20000)
    (hr : log R ≤ L / 20) (hs : (s : ℝ) * L ≤ R / 100) :
    (((1 + R * 2 ^ (24 * m + 1)) ^ s * 2 ^ (R / 4) : ℕ) : ℝ) / (2 : ℝ) ^ R ≤
      exp (-(R : ℝ) / 4) := by
  by_cases hR0 : R = 0
  · simp [hR0]
  have hR : 1 ≤ (R : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hR0
  have hpos : 0 < (R : ℝ) := by linarith
  have ha : log (1 + R * (2 : ℝ) ^ (24 * m + 1)) ≤ L := by
    have h : 1 ≤ (R : ℝ) * 2 ^ (24 * m + 1) :=
      one_le_mul_of_one_le_of_one_le hR (one_le_pow₀ (by norm_num))
    have h' : 1 + R * (2 : ℝ) ^ (24 * m + 1) ≤ 2 * (R * 2 ^ (24 * m + 1) : ℝ) := by
      linarith
    refine (log_le_log (by positivity) h').trans ?_
    rw [log_mul (by positivity) (by positivity), log_mul hpos.ne' (by positivity), log_pow]
    push_cast
    have ht : log 2 ≤ 1 := by linarith [log_two_lt_d9]
    linarith [mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 24 * m + 1)]
  push_cast
  rw [← log_le_iff_le_exp (by positivity), log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow]
  have hq : ((R / 4 : ℕ) : ℝ) ≤ R / 4 := by
    simpa using (Nat.cast_div_le (α := ℝ) (m := R) (n := 4))
  have h2 : 1 / 2 ≤ log 2 := by linarith [log_two_gt_d9]
  have hq' := mul_le_mul_of_nonneg_right hq (by linarith : 0 ≤ log 2)
  have hR' := mul_le_mul_of_nonneg_left h2 hpos.le
  have hs' := mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ s)
  linarith only [hq', hR', hs', hs, hpos]

private theorem cost_log_target {L z : ℝ} {d : ℕ} (hL : 80000 ≤ L)
    (hd : (d : ℝ) ≤ L / 5000) (hlog : log z = L / 40) :
    log (4 * (2 : ℝ) ^ (d + 1) * z) ≤ L / 38 := by
  have hz' : z ≠ 0 := by
    intro he
    rw [he, log_zero] at hlog
    linarith
  rw [log_mul (by positivity) hz', log_mul (by positivity) (by positivity), log_pow]
  push_cast
  have h2 : log 2 ≤ 1 := by linarith [log_two_lt_d9]
  have h4 : log 4 ≤ 4 - 1 := log_le_sub_one_of_pos (by norm_num)
  linarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ d + 1)]

private theorem cost_log_dense {L : ℝ} {s q d : ℕ}
    (hd : (d : ℝ) ≤ L / 5000) (hs : 0 < (s : ℝ)) (hs' : L / 25 - 2 ≤ log s)
    (hq : 0 < (q : ℝ)) (hq' : log q ≤ L / 200) :
    L / 38 ≤ log ((s : ℝ) * (1 / 2) ^ d * (8 / (q : ℝ) ^ 2)) := by
  rw [log_mul (by positivity) (by positivity), log_mul hs.ne' (by positivity), log_pow,
    log_div (by norm_num) (by norm_num), log_one, log_div (by norm_num) (by positivity), log_pow]
  push_cast
  have h2 : log 2 ≤ 1 := by linarith [log_two_lt_d9]
  have h8 : 2 ≤ log 8 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]
    push_cast
    linarith [log_two_gt_d9]
  linarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ d)]

private theorem cost_sum_le {P : ℕ} {z : ℝ} (hP : 1 ≤ (P : ℝ)) (hz : 1 ≤ z) :
    exp (-(4 * P * z)) + exp (-(4 * P * z)) ≤ (exp (-z) / 2) ^ P := by
  rw [← two_mul]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by norm_num) (by positivity), log_exp, log_pow,
    log_div (by positivity) (by norm_num), log_exp]
  have h2 : log 2 ≤ 1 := by linarith [log_two_lt_d9]
  have hq := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ P)
  have hp := mul_le_mul_of_nonneg_left hz (by positivity : (0 : ℝ) ≤ P)
  linarith

/-- At the parameters of Section 15 both terms in the conditional cost are
small enough to take all the prescribed roots and reserve half the error
budget for a failed selection. The logarithmic size condition here concerns
this cost estimate alone. -/
theorem cost_le {n : ℝ} {R m s q : ℕ} (hn : 0 < n) (hlog : 80000 ≤ log n)
    (hR : R = ⌊n ^ (1 / 20 : ℝ)⌋₊) (hm : (m : ℝ) ≤ log n / 20000)
    (hs : s = ⌊(R : ℝ) / (100 * log n)⌋₊) (hq : q = 2 ^ ⌊log n / log 2 / 200⌋₊) :
    cost R m s (4 * m - 3) q ≤ (exp (-(n ^ (1 / 40 : ℝ))) / 2) ^ (2 ^ (4 * m - 3 + 1) : ℕ) := by
  let d := 4 * m - 3
  let z := n ^ (1 / 40 : ℝ)
  have h1 := (log_nonneg_iff hn).mp (by linarith)
  have hz : 1 ≤ z := one_le_rpow h1 (by norm_num)
  have hz' : log z = log n / 40 := by
    unfold z
    rw [log_rpow hn]
    ring
  have hd : (d : ℝ) ≤ log n / 5000 := by
    have hle : (d : ℝ) ≤ 4 * m := by exact_mod_cast Nat.sub_le (4 * m) 3
    linarith
  have ht := cost_log_target hlog hd hz'
  have hR0 := floor_log_bounds (one_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 1 / 20))
  rw [← hR, log_rpow hn, one_div_mul_eq_div] at hR0
  obtain ⟨hR1, hr, hr'⟩ := hR0
  obtain ⟨hsp, hsl, hsu⟩ := sparse_count_log hlog hr hs
  have hqpos : (0 : ℝ) < q := by rw [hq]; positivity
  have hqu : log q ≤ log n / 200 := by
    have h2 : 0 < log 2 := log_pos (by norm_num)
    have h := Nat.floor_le (show 0 ≤ log n / log 2 / 200 by
      exact div_nonneg (div_nonneg (by linarith) h2.le) (by norm_num))
    rw [hq, Nat.cast_pow, Nat.cast_ofNat, log_pow]
    refine (mul_le_mul_of_nonneg_right h h2.le).trans_eq ?_
    field_simp
  have hP : (1 : ℝ) ≤ ↑(2 ^ (d + 1) : ℕ) := by
    push_cast
    exact one_le_pow₀ (by norm_num)
  refine le_trans ?_ (cost_sum_le hP hz)
  rw [Nat.cast_pow, Nat.cast_ofNat]
  apply add_le_add
  · refine (sparse_term_le hlog hm hr' hsu).trans (exp_le_exp.mpr ?_)
    rw [neg_div, neg_le_neg_iff]
    have hp : 0 < (R : ℝ) := by linarith
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_div hp.ne' (by norm_num)]
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
  · rw [neg_mul, neg_mul, exp_le_exp, neg_le_neg_iff]
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    exact ht.trans (cost_log_dense hd hsp hsl hqpos hqu)

end JonesBounds
