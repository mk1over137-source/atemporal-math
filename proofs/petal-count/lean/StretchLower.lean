/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this part of the Lean proof for the petal count manuscript.
-/
import StretchLowerWalk
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A stretched exponential lower bound for the stage sum

The main result is `stageCount_lower_explicit`: `27 ^ n * n! * exp (-20 * n ^ (1 / 3))` is at most
`PetalUpper.stageCount 0 1 n`, for every `n`. The proof is a deterministic induction over the
states of `StretchLowerWalk`. A state with `v` slots and pairs after `s` steps is kept in the
growing strip `v ≤ 6 * (s + 2) ^ (1 / 3)`. In this strip the count is compared with the product of
the test function `u + u ^ 2 / L ^ 2`, `u = v * (L - v)`, `L = 6 * (s + 2) ^ (1 / 3)`, and the
factor `exp (11 * (s + 2) ^ (1 / 3))`, which pays for the weights and for the killing at the
boundary. No finite computation is needed.
-/

namespace StretchLower

open PetalUpper

/-! ## The test function of a strip -/

/-- The test function `u + u ^ 2 / L ^ 2`, `u = v * (L - v)`, of the strip `0 < v < L`. -/
noncomputable def test (L v : ℝ) : ℝ := v * (L - v) + (v * (L - v)) ^ 2 / L ^ 2

theorem test_nonneg {L v : ℝ} (hv : 0 ≤ v) (h : v ≤ L) : 0 ≤ test L v := by
  have h1 : 0 ≤ v * (L - v) := mul_nonneg hv (sub_nonneg.mpr h)
  unfold test
  positivity

/-- A wider strip has a larger test function. -/
theorem test_mono {L L' v : ℝ} (hv : 0 ≤ v) (hL : 0 < L) (h : v ≤ L) (h' : L ≤ L') :
    test L v ≤ test L' v := by
  have hL' : 0 < L' := hL.trans_le h'
  have e (M : ℝ) (hM : 0 < M) : test M v = v * (M - v) + (v * (1 - v / M)) ^ 2 := by
    unfold test
    field_simp
  rw [e L hL, e L' hL']
  have h1 : v / L' ≤ v / L := div_le_div_of_nonneg_left hv hL h'
  have h2 : v / L ≤ 1 := (div_le_one hL).mpr h
  gcongr

/-- The mean of the test function over the steps `-1` (weight 2/3) and `+2` (weight 1/3). -/
theorem test_mean {L : ℝ} (hL : 0 < L) (v : ℝ) :
    2 / 3 * test L (v - 1) + 1 / 3 * test L (v + 2) =
      test L v - (12 * (v * (L - v)) + 4 * (L - 2 * v) - 6) / L ^ 2 := by
  unfold test
  field_simp
  ring

/-- One step of the walk loses at most the factor `1 - 16 / L ^ 2`. -/
theorem test_step {L v : ℝ} (hv : 1 ≤ v) (h : v ≤ L) :
    (1 - 16 / L ^ 2) * test L v ≤ 2 / 3 * test L (v - 1) + 1 / 3 * test L (v + 2) := by
  have hL : 0 < L := by linarith
  rw [test_mean hL, sub_mul, one_mul, div_mul_eq_mul_div]
  have h1 : v * (L - v) ≤ test L v := by
    unfold test
    have : 0 ≤ (v * (L - v)) ^ 2 / L ^ 2 := by positivity
    linarith
  have h2 : L - 2 * v ≤ v * (L - v) := by nlinarith
  gcongr
  linarith

/-- Beyond the upper end of the strip the test function is not positive. -/
theorem test_over {L v : ℝ} (hL : 6 ≤ L) (h : v ≤ L) (h' : L < v + 2) : test L (v + 2) ≤ 0 := by
  have hL0 : 0 < L := by linarith
  have e : test L (v + 2) =
      ((v + 2) * (L - (v + 2))) * (L ^ 2 + (v + 2) * (L - (v + 2))) / L ^ 2 := by
    unfold test
    field_simp
  rw [e]
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  apply mul_nonpos_of_nonpos_of_nonneg
  · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  · nlinarith

/-- The quotient of the test function by `v` decreases, here for a step of length two. -/
theorem test_ratio {L v : ℝ} (hv : 0 ≤ v) (h : v + 2 ≤ L) :
    v * test L (v + 2) ≤ (v + 2) * test L v := by
  have hL0 : 0 < L := by linarith
  have e : (v + 2) * test L v - v * test L (v + 2) =
      v * (v + 2) * (2 * (L ^ 2 - (L - v - 2) ^ 2) + 4 * v * (L - v - 1)) / L ^ 2 := by
    unfold test
    field_simp
    ring
  have h1 : (L - v - 2) ^ 2 ≤ L ^ 2 := by gcongr <;> linarith
  have h2 : 0 ≤ v * (L - v - 1) := mul_nonneg hv (by linarith)
  have h3 : 0 ≤ v * (v + 2) * (2 * (L ^ 2 - (L - v - 2) ^ 2) + 4 * v * (L - v - 1)) / L ^ 2 := by
    apply div_nonneg _ (by positivity)
    apply mul_nonneg (by positivity)
    nlinarith
  linarith

/-! ## Cube roots -/

/-- The cube root of `s + 2`. The strip after `s` steps has the width `6 * root s`. -/
noncomputable def root (s : ℕ) : ℝ := ((s : ℝ) + 2) ^ ((1 : ℝ) / 3)

theorem cube_rpow {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

theorem root_cube (s : ℕ) : root s ^ 3 = (s : ℝ) + 2 := cube_rpow (by positivity)

theorem root_pos (s : ℕ) : 0 < root s := by
  unfold root
  positivity

theorem one_le_root (s : ℕ) : 1 ≤ root s := by
  by_contra h
  have h1 := pow_le_one₀ (n := 3) (root_pos s).le (not_le.mp h).le
  rw [root_cube] at h1
  linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]

theorem root_mono {s t : ℕ} (h : s ≤ t) : root s ≤ root t := by
  unfold root
  gcongr

/-- The increment of the cube root. -/
theorem root_succ (s : ℕ) : 1 / (3 * root (s + 1) ^ 2) ≤ root (s + 1) - root s := by
  have hy := root_pos s
  have hz := root_pos (s + 1)
  have hyz := root_mono (Nat.le_succ s)
  have h1 := root_cube s
  have h2 := root_cube (s + 1)
  push_cast at h2
  rw [div_le_iff₀ (by positivity)]
  have h3 : (root (s + 1) - root s) *
      (root (s + 1) ^ 2 + root (s + 1) * root s + root s ^ 2) = 1 := by
    linear_combination h2 - h1
  rw [← h3]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hyz)
  nlinarith

/-- The polynomial inequality behind the constants: the growth of `exp (11 * root s)` pays for the
loss of one step, with `q = root (s + 1) ^ 2`. -/
theorem gain_poly {q : ℝ} (hq : 2 ≤ q) :
    1 ≤ (1 + 11 / (3 * q) + (11 / (3 * q)) ^ 2 / 2) * (1 - (3 / (q + 39 / 10) + 4 / (9 * q))) := by
  obtain ⟨w, hw, rfl⟩ : ∃ w : ℝ, 0 ≤ w ∧ q = 2 + w := ⟨q - 2, by linarith, by ring⟩
  rw [← sub_nonneg]
  have e : (1 + 11 / (3 * (2 + w)) + (11 / (3 * (2 + w))) ^ 2 / 2) *
      (1 - (3 / (2 + w + 39 / 10) + 4 / (9 * (2 + w)))) - 1 =
      (360 * w ^ 3 + 12948 * w ^ 2 + 42137 * w + 16486) /
        (162 * (2 + w) ^ 3 * (10 * (2 + w + 39 / 10))) := by
    field_simp
    ring
  rw [e]
  positivity

/-- The gain factor at a step pays for the loss of the step. -/
theorem gain_step (s : ℕ) :
    Real.exp (11 * root s) ≤ Real.exp (11 * root (s + 1)) *
      (1 - (3 / (root (s + 1) ^ 2 + 39 / 10) + 4 / (9 * root (s + 1) ^ 2))) := by
  have hc := root_cube (s + 1)
  have hz := one_le_root (s + 1)
  push_cast at hc
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hq : 2 ≤ root (s + 1) ^ 2 := by
    by_contra h
    have h1 : root (s + 1) < 3 / 2 := by nlinarith
    nlinarith
  have hinc := root_succ s
  set z := root (s + 1)
  set l := 3 / (z ^ 2 + 39 / 10) + 4 / (9 * z ^ 2)
  have hx : 0 ≤ 11 / (3 * z ^ 2) := by positivity
  have h1 := Real.quadratic_le_exp_of_nonneg hx
  have h2 := gain_poly hq
  have h3 : 0 ≤ 1 - l := by
    by_contra h
    have : (1 + 11 / (3 * z ^ 2) + (11 / (3 * z ^ 2)) ^ 2 / 2) * (1 - l) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_le.mp h).le
    linarith
  have h4 : 1 ≤ Real.exp (11 * z - 11 * root s) * (1 - l) := by
    refine h2.trans (mul_le_mul_of_nonneg_right (h1.trans (Real.exp_le_exp.mpr ?_)) h3)
    calc 11 / (3 * z ^ 2) = 11 * (1 / (3 * z ^ 2)) := by ring
      _ ≤ 11 * (z - root s) := by gcongr
      _ = _ := by ring
  calc Real.exp (11 * root s) = Real.exp (11 * root s) * 1 := (mul_one _).symm
    _ ≤ Real.exp (11 * root s) * (Real.exp (11 * z - 11 * root s) * (1 - l)) := by gcongr
    _ = _ := by rw [← mul_assoc, ← Real.exp_add]; ring_nf

/-- One step of the walk. In the state `(t, v)` after `s` steps, `3 * t + 1 = s + v`, with
`1 ≤ v` in the strip, the potential `exp (11 * root s) * test (6 * root s) v` is at most its
mean after the step. The step `+2` carries the weight `1 - J / (2 * (t + 1))` of the stage sum,
and it contributes nothing if it leaves the strip. -/
theorem potential_step {s : ℕ} {t v J : ℝ} (ht : 3 * t + 1 = s + v) (hv : 1 ≤ v)
    (h : v ≤ 6 * root s) (hJ : J ≤ v) :
    Real.exp (11 * root s) * test (6 * root s) v ≤ Real.exp (11 * root (s + 1)) *
      (2 / 3 * test (6 * root (s + 1)) (v - 1) +
        1 / 3 * ((1 - J / (2 * (t + 1))) * max (test (6 * root (s + 1)) (v + 2)) 0)) := by
  have hc := root_cube (s + 1)
  have hz := one_le_root (s + 1)
  have hy := root_pos s
  have hyz := root_mono (Nat.le_succ s)
  push_cast at hc
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hg := gain_step s
  rw [Nat.succ_eq_add_one] at hyz
  set z := root (s + 1)
  have hL : v ≤ 6 * z := by linarith
  have ht0 : 0 < t + 1 := by linarith
  have h0 : 0 ≤ test (6 * z) v := test_nonneg (by linarith) hL
  have hm : test (6 * root s) v ≤ test (6 * z) v :=
    test_mono (by linarith) (by positivity) h (by linarith)
  have hstep := test_step hv hL
  have e1 : 16 / (6 * z) ^ 2 = 4 / (9 * z ^ 2) := by field_simp; norm_num
  rw [e1] at hstep
  have key : (1 - (3 / (z ^ 2 + 39 / 10) + 4 / (9 * z ^ 2))) * test (6 * z) v ≤
      2 / 3 * test (6 * z) (v - 1) +
        1 / 3 * ((1 - J / (2 * (t + 1))) * max (test (6 * z) (v + 2)) 0) := by
    rcases le_or_gt (v + 2) (6 * z) with hin | hout
    · have h2 : 0 ≤ test (6 * z) (v + 2) := test_nonneg (by linarith) hin
      rw [max_eq_left h2]
      have hr := test_ratio (by linarith) hin
      have h3 : J * test (6 * z) (v + 2) ≤ (v + 2) * test (6 * z) v :=
        (mul_le_mul_of_nonneg_right hJ h2).trans hr
      have h4 : (v + 2) / (6 * (t + 1)) ≤ 3 / (z ^ 2 + 39 / 10) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h5 : 3 * (t + 1) = z ^ 3 - 1 + v := by linarith
        have h6 : (v + 2) * (z ^ 2 - 21 / 10) ≤ 6 * (z ^ 3 - 3) := by
          have h7 : 10 / 7 ≤ z := by
            by_contra hlt
            have h8 : z ^ 3 < (10 / 7) ^ 3 := by gcongr; exact not_le.mp hlt
            norm_num at h8
            linarith
          rcases le_total 0 (z ^ 2 - 21 / 10) with h8 | h8
          · have h9 := mul_le_mul_of_nonneg_right hin h8
            linarith
          · have h9 : (v + 2) * (z ^ 2 - 21 / 10) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by linarith) h8
            linarith
        linarith
      have h5 : 1 / 3 * (J / (2 * (t + 1)) * test (6 * z) (v + 2)) ≤
          3 / (z ^ 2 + 39 / 10) * test (6 * z) v := by
        calc _ = J * test (6 * z) (v + 2) / (6 * (t + 1)) := by field_simp; ring
          _ ≤ (v + 2) * test (6 * z) v / (6 * (t + 1)) := by gcongr
          _ = (v + 2) / (6 * (t + 1)) * test (6 * z) v := by ring
          _ ≤ _ := by gcongr
      linarith
    · have h2 := test_over (by linarith) hL hout
      rw [max_eq_right h2]
      have h3 : 0 ≤ 3 / (z ^ 2 + 39 / 10) * test (6 * z) v := by positivity
      linarith
  calc _ ≤ Real.exp (11 * root s) * test (6 * z) v := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right hg h0
    _ = Real.exp (11 * z) *
        ((1 - (3 / (z ^ 2 + 39 / 10) + 4 / (9 * z ^ 2))) * test (6 * z) v) := by ring
    _ ≤ _ := by gcongr

/-! ## The induction over the states of the stage sum -/

/-- The lower bound for a state with `t` inserted and `r` remaining pairs, after `s` steps and
with `v` slots and pairs in the current stage; `n = t + r`, and `D` is a normalization. -/
noncomputable def bound (n : ℕ) (D : ℝ) (t r s v : ℕ) : ℝ :=
  27 ^ r * ((n.factorial : ℝ) / t.factorial) * (3 / 2) ^ v *
    (Real.exp (11 * root s) * test (6 * root s) v) * D

/-- Every state inside the growing strip satisfies the lower bound, if the normalization `D`
is so small that this is true at the end, where no pair remains and the count is one. -/
theorem refined_lower {n : ℕ} {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ s v : ℕ, s + v = 3 * n + 1 → (v : ℝ) ≤ 6 * root s →
      (3 / 2) ^ v * (Real.exp (11 * root s) * test (6 * root s) v) * D ≤ 1)
    (m j p r s : ℕ) (hn : m + j + r = n) (hs : 3 * (m + j) + 1 = s + (p + j))
    (hv : ((p + j : ℕ) : ℝ) ≤ 6 * root s) :
    bound n D (m + j) r s (p + j) ≤ refined m j p r := by
  match r, p with
  | 0, p =>
    rw [add_zero] at hn
    have hne : (n.factorial : ℝ) ≠ 0 := by positivity
    rw [refined_zero, bound, hn, div_self hne, pow_zero, one_mul, one_mul, Nat.cast_one]
    exact hD s (p + j) (by omega) hv
  | r + 1, 0 =>
    match j with
    | 0 => simp [bound, test]
    | j + 1 =>
      have h := refined_lower hD0 hD (m + (j + 1)) 0 (j + 1) (r + 1) s (by omega) (by omega)
        (by simpa using hv)
      rw [refined_start, ← refined_no_slot] at h
      simpa using h
  | r + 1, p + 1 =>
    have hmono := root_mono (Nat.le_succ s)
    rw [Nat.succ_eq_add_one] at hmono
    have hv' : ((p : ℝ) + 1 + j) ≤ 6 * root s := by exact_mod_cast hv
    have h1 := refined_lower hD0 hD m j p (r + 1) (s + 1) (by omega) (by omega)
      (by push_cast; linarith)
    have hstep := potential_step (s := s) (t := (m : ℝ) + j) (v := (p : ℝ) + 1 + j)
      (J := (j : ℝ) + 1) (by exact_mod_cast hs) (by linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p),
        (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) hv' (by linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)])
    have ht : (0 : ℝ) < (m : ℝ) + j + 1 := by positivity
    have hf : (((m + j + 1).factorial : ℕ) : ℝ) = ((m : ℝ) + j + 1) * (m + j).factorial := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hf0 : (0 : ℝ) < (m + j).factorial := by positivity
    set Q : ℝ := 27 ^ (r + 1) * ((n.factorial : ℝ) / (m + j).factorial) * (3 / 2) ^ (p + 1 + j) * D
      with hQ
    have hQ0 : 0 ≤ Q := by positivity
    have h2 : Q * (Real.exp (11 * root (s + 1)) * (1 / 3 * ((1 - ((j : ℝ) + 1) /
          (2 * ((m : ℝ) + j + 1))) * max (test (6 * root (s + 1)) ((p : ℝ) + 1 + j + 2)) 0))) ≤
        2 * (2 * m + j + 1) * (refined m (j + 1) (p + 2) r : ℝ) := by
      rcases le_or_gt ((p : ℝ) + 1 + j + 2) (6 * root (s + 1)) with hin | hout
      · have h3 := refined_lower hD0 hD m (j + 1) (p + 2) r (s + 1) (by omega) (by omega)
          (by push_cast; linarith)
        rw [max_eq_left (test_nonneg (by positivity) hin)]
        calc _ = 2 * (2 * m + j + 1) * bound n D (m + (j + 1)) r (s + 1) (p + 2 + (j + 1)) := by
              rw [bound, hQ, ← add_assoc m j 1, hf]
              rw [show p + 2 + (j + 1) = p + 1 + j + 2 by omega, pow_add _ (p + 1 + j) 2]
              push_cast
              field_simp
              ring
          _ ≤ _ := by gcongr
      · rw [max_eq_right (test_over (by linarith [one_le_root (s + 1)]) (by linarith) hout)]
        simp only [mul_zero]
        positivity
    have h3 : Q * (Real.exp (11 * root (s + 1)) *
        (2 / 3 * test (6 * root (s + 1)) ((p : ℝ) + 1 + j - 1))) ≤ refined m j p (r + 1) := by
      refine le_of_eq_of_le ?_ h1
      rw [bound, hQ, show p + 1 + j = p + j + 1 by omega, pow_succ _ (p + j),
        show (p : ℝ) + 1 + j - 1 = p + j by ring]
      push_cast
      ring
    rw [refined_step]
    calc bound n D (m + j) (r + 1) s (p + 1 + j) =
          Q * (Real.exp (11 * root s) * test (6 * root s) ((p : ℝ) + 1 + j)) := by
          rw [bound, hQ]
          push_cast
          ring
      _ ≤ Q * _ := mul_le_mul_of_nonneg_left hstep hQ0
      _ ≤ _ := by
          push_cast
          linarith
termination_by (r, p + j, j)

/-! ## The conclusion -/

theorem test_le {L v : ℝ} (hv : 0 ≤ v) (h : v ≤ L) : test L v ≤ 5 / 16 * L ^ 2 := by
  rcases eq_or_lt_of_le (hv.trans h) with h0 | hL
  · have : v = 0 := by linarith
    subst this
    simp [test]
    positivity
  · have h1 : v * (L - v) ≤ L ^ 2 / 4 := by nlinarith [sq_nonneg (L - 2 * v)]
    have h2 : 0 ≤ v * (L - v) := mul_nonneg hv (sub_nonneg.mpr h)
    have h3 : (v * (L - v)) ^ 2 / L ^ 2 ≤ L ^ 2 / 16 := by
      rw [div_le_iff₀ (by positivity)]
      calc (v * (L - v)) ^ 2 ≤ (L ^ 2 / 4) ^ 2 := by gcongr
        _ = _ := by ring
    unfold test
    linarith

/-- The normalization used at the end. -/
noncomputable def norm (n : ℕ) : ℝ :=
  Real.exp (-(673 / 50 * root (3 * n))) / (45 / 4 * root (3 * n) ^ 2)

theorem three_halves_pow (v : ℕ) : (3 / 2 : ℝ) ^ v ≤ Real.exp (41 / 100 * v) := by
  have h := Real.sum_le_exp_of_nonneg (x := 41 / 100) (by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [mul_comm, Real.exp_natCast_mul]
  gcongr
  linarith

theorem norm_spec (n s v : ℕ) (h : s + v = 3 * n + 1) (hv : (v : ℝ) ≤ 6 * root s) :
    (3 / 2) ^ v * (Real.exp (11 * root s) * test (6 * root s) v) * norm n ≤ 1 := by
  rcases Nat.eq_zero_or_pos v with rfl | hv0
  · simp [test]
  have hw := root_pos (3 * n)
  have hy := root_pos s
  have hyw : root s ≤ root (3 * n) := root_mono (by omega)
  have ht0 := test_nonneg (Nat.cast_nonneg v) hv
  have ht : test (6 * root s) v ≤ 45 / 4 * root (3 * n) ^ 2 := by
    calc _ ≤ 5 / 16 * (6 * root s) ^ 2 := test_le (Nat.cast_nonneg v) hv
      _ ≤ 5 / 16 * (6 * root (3 * n)) ^ 2 := by gcongr
      _ = _ := by ring
  have h1 : (3 / 2 : ℝ) ^ v ≤ Real.exp (123 / 50 * root (3 * n)) :=
    (three_halves_pow v).trans (Real.exp_le_exp.mpr (by linarith))
  have hn0 : 0 ≤ norm n := by unfold norm; positivity
  calc _ ≤ Real.exp (123 / 50 * root (3 * n)) * (Real.exp (11 * root (3 * n)) *
        (45 / 4 * root (3 * n) ^ 2)) * norm n := by gcongr
    _ = Real.exp (123 / 50 * root (3 * n) + 11 * root (3 * n) + -(673 / 50 * root (3 * n))) := by
      rw [norm, Real.exp_add, Real.exp_add]
      field_simp
    _ = 1 := by
      rw [show 123 / 50 * root (3 * n) + 11 * root (3 * n) + -(673 / 50 * root (3 * n)) = 0 by ring,
        Real.exp_zero]
    _ ≤ 1 := le_rfl

/-- The numerical estimate at the beginning of the walk. -/
theorem start_value {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-20 * (n : ℝ) ^ ((1 : ℝ) / 3)) ≤
      3 / 2 * (Real.exp (11 * root 0) * test (6 * root 0) 1) * norm n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx1 : 1 ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := Real.one_le_rpow hn' (by norm_num)
  have hx3 := cube_rpow (x := (n : ℝ)) (by linarith)
  have hw3 := root_cube (3 * n)
  have hw := root_pos (3 * n)
  have h03 := root_cube 0
  have h00 := root_pos 0
  push_cast at hw3 h03
  unfold norm
  set x := (n : ℝ) ^ ((1 : ℝ) / 3)
  set w := root (3 * n)
  set y := root 0
  have hy : 5 / 4 ≤ y := by
    by_contra h
    have h1 : y ^ 3 < (5 / 4) ^ 3 := by gcongr; exact not_le.mp h
    norm_num at h1
    linarith
  have hwx : w ≤ 29 / 20 * x + 27 / 100 := by
    by_contra h
    have h1 : (29 / 20 * x + 27 / 100) ^ 3 < w ^ 3 := by gcongr; exact not_le.mp h
    nlinarith [mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hx1), sq_nonneg x,
      pow_pos (zero_lt_one.trans_le hx1) 3]
  have htest : 13 / 2 ≤ test (6 * y) 1 := by
    unfold test
    have : 0 ≤ (1 * (6 * y - 1)) ^ 2 / (6 * y) ^ 2 := by positivity
    linarith
  have hw2 : 45 / 4 * w ^ 2 ≤ 250 * Real.exp (3 / 10 * w) := by
    have := Real.quadratic_le_exp_of_nonneg (x := 3 / 10 * w) (by positivity)
    nlinarith
  have hbig : 26 ≤ Real.exp 10 := by
    have := Real.quadratic_le_exp_of_nonneg (x := 10) (by norm_num)
    linarith
  rw [mul_div_assoc', le_div_iff₀ (by positivity)]
  calc Real.exp (-20 * x) * (45 / 4 * w ^ 2) ≤
        Real.exp (-20 * x) * (250 * Real.exp (3 / 10 * w)) := by gcongr
    _ ≤ Real.exp (-20 * x) * (39 / 4 * Real.exp 10 * Real.exp (3 / 10 * w)) := by
        gcongr
        linarith
    _ = 39 / 4 * Real.exp (-20 * x + 10 + 3 / 10 * w) := by
        rw [Real.exp_add, Real.exp_add]
        ring
    _ ≤ 39 / 4 * Real.exp (11 * y + -(673 / 50 * w)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
    _ = 3 / 2 * (Real.exp (11 * y) * (13 / 2)) * Real.exp (-(673 / 50 * w)) := by
        rw [Real.exp_add]
        ring
    _ ≤ _ := by gcongr

/-- The lower half of the stretched exponential for the stage sum, with an explicit constant:
the weighted number `stageCount 0 1 n` of stage encodings of `n` pairs is at least
`27 ^ n * n! * exp (-20 * n ^ (1 / 3))`, for every natural number `n`. -/
theorem stageCount_lower_explicit (n : ℕ) :
    27 ^ n * (n.factorial : ℝ) * Real.exp (-20 * (n : ℝ) ^ ((1 : ℝ) / 3)) ≤ stageCount 0 1 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [stageCount]
  have hn0 : 0 ≤ norm n := by unfold norm; positivity
  have h := refined_lower hn0 (norm_spec n) 0 0 1 n 0 (by omega) (by omega)
    (by push_cast; linarith [one_le_root 0])
  rw [refined_start] at h
  refine le_trans ?_ h
  calc _ ≤ 27 ^ n * (n.factorial : ℝ) *
        (3 / 2 * (Real.exp (11 * root 0) * test (6 * root 0) 1) * norm n) := by
        gcongr
        exact start_value hn
    _ = _ := by
        simp [bound]
        ring

end StretchLower
