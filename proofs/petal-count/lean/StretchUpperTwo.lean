/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this part of the Lean proof for the petal count manuscript.
-/
import StretchUpperStage
import PetalGrowth
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The stretched exponential upper bound with exponent 2

`stageCount_two` bounds the stage sum and `F_two` the count `F` of cancellable permutations of
`2n+1` entries, for every `n`. Let `e = 3/(5 (m+27)^(1/3))`, where `m` is the number of pairs already
placed, and `u = 1/(1+e)`. With `p` open slots the potential is `(3/2)^p (7 - 6 u^p)` times a factor
that depends on `m`. The one-stage inequality compares it with `7 - 6 θ^k`, where
`θ = (1-2e)(1+e)`.
-/

namespace StretchUpper

open Finset PetalUpper PetalCyclic

/-- Passage from the stage sum to the count `F` of cancellable permutations. -/
theorem F_le_stageCount (n : ℕ) :
    (F (2*n+1) : ℝ) ≤ (2*(n:ℝ)+1)^2 * stageCount 0 1 n := by
  have h := (upper_cut n).trans (Nat.mul_le_mul_left _ (PetalUpper.timed_le n))
  exact_mod_cast h

/-- The exponent of one stage. With `Y³ = y³ + k` the number `2(Y-y) - k(k+1)/(4Y³)` is
nonpositive or at most `(k/Y²)(2/3 - k/(4Y))`. -/
private theorem exponent_bound {y Y k : ℝ} (hy : 3 ≤ y) (hk : 0 < k) (hY : Y^3 = y^3 + k)
    (hyY : y < Y) :
    2*(Y-y) - k*(k+1)/(4*Y^3) ≤ 0 ∨
      2*(Y-y) - k*(k+1)/(4*Y^3) ≤ k/Y^2 * (2/3 - k/(4*Y)) := by
  have hY0 : 0 < Y := by linarith
  set d := Y - y with hd
  have hd0 : 0 < d := by linarith
  set Q := Y^2 + Y*y + y^2 with hQ
  have hQ0 : 0 < Q := by positivity
  have hkQ : k = d*Q := by rw [hd, hQ]; linarith [show (Y-y)*(Y^2+Y*y+y^2) = Y^3 - y^3 by ring]
  by_cases h : 8*d*Y ≤ 3*y
  · right
    have h1 : 24*Y^3 ≤ Q*(8*Y+3) := by
      have h2 : Q = 3*Y^2 - 3*Y*d + d^2 := by rw [hQ, hd]; ring
      have h3 : 0 ≤ d^2*(8*Y+3) := by positivity
      have h4 : 0 ≤ Y*(3*y - 8*d*Y) := mul_nonneg hY0.le (by linarith)
      have h5 : y = Y - d := by rw [hd]; ring
      rw [h5] at h4
      rw [h2]
      nlinarith
    have h2 : 2*d ≤ k/Y^2*(2/3) + k/(4*Y^3) := by
      have h3 : k/Y^2*(2/3) + k/(4*Y^3) = d*(Q*(8*Y+3))/(12*Y^3) := by
        rw [hkQ]; field_simp; ring
      rw [h3, le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left h1 hd0.le
      nlinarith
    have h3 : k*(k+1)/(4*Y^3) = k/Y^2*(k/(4*Y)) + k/(4*Y^3) := by field_simp
    rw [h3, mul_sub]
    linarith
  · left
    push Not at h
    have key : 8*Y^3 ≤ d*Q^2 := by
      by_cases h9 : Y ≤ 9*d
      · have h1 : 3*Y*y ≤ Q := by rw [hQ]; nlinarith [sq_nonneg (Y-y)]
        have h2 : (3*Y*y)^2 ≤ Q^2 := pow_le_pow_left₀ (by positivity) h1 2
        have h3 : 9 ≤ y^2 := by nlinarith
        calc
          8*Y^3 ≤ Y^3*y^2 := by nlinarith [pow_pos hY0 3]
          _ = Y/9*(3*Y*y)^2 := by ring
          _ ≤ d*Q^2 := mul_le_mul (by linarith) h2 (by positivity) hd0.le
      · push Not at h9
        have h1 : 8/9*Y ≤ y := by linarith
        have h2 : 217/81*Y^2 ≤ Q := by
          rw [hQ]
          nlinarith [mul_le_mul_of_nonneg_left h1 hY0.le,
            pow_le_pow_left₀ (by positivity) h1 2]
        have h3 : (217/81*Y^2)^2 ≤ Q^2 := pow_le_pow_left₀ (by positivity) h2 2
        have h4 : 8*Y*(8*Y^3) ≤ 8*Y*(d*Q^2) := by
          calc
            8*Y*(8*Y^3) = 64*Y^4 := by ring
            _ ≤ 9*(217/81*Y^2)^2 := by nlinarith [pow_pos hY0 4]
            _ ≤ (8*d*Y)*Q^2 := mul_le_mul (by linarith) h3 (by positivity) (by positivity)
            _ = _ := by ring
        exact le_of_mul_le_mul_left h4 (by positivity)
    rw [sub_nonpos, le_div_iff₀ (by positivity)]
    calc
      2*d*(4*Y^3) = d*(8*Y^3) := by ring
      _ ≤ d*(d*Q^2) := mul_le_mul_of_nonneg_left key hd0.le
      _ = k*k := by rw [hkQ]; ring
      _ ≤ k*(k+1) := by nlinarith

/-- One stage for the potential `7 - 6 θ^k` with `e = 3/(5Y)`. -/
private theorem one_stage_two {Y s : ℝ} (hY : 3 ≤ Y) (k : ℕ)
    (hs : s ≤ 0 ∨ s ≤ k/Y^2 * (2/3 - k/(4*Y))) :
    Real.exp s * (7 - 6*((1+3/(5*Y))⁻¹)^k) ≤
      7 - 6*((1-2*(3/(5*Y)))*(1+3/(5*Y)))^k := by
  have hY0 : 0 < Y := by linarith
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  set e := 3/(5*Y) with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1/5 := by
    rw [he, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  set q := 3*e^2 + 2*e^3 with hq
  have hq0 : 0 < q := by positivity
  have hq1 : 0 ≤ 1 - q := by rw [hq]; nlinarith [mul_nonneg he0.le he0.le]
  set v := ((1+e)⁻¹)^k with hv
  have hv0 : 0 < v := by positivity
  have hv1 : v ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have hθ : ((1-2*e)*(1+e))^k = v * (1-q)^k := by
    rw [hv, ← mul_pow]
    congr 1
    have : 1 + e ≠ 0 := by positivity
    field_simp
    rw [hq]
    ring
  rw [hθ]
  have hr0 : 0 ≤ (1-q)^k := pow_nonneg hq1 k
  have hr1 : (1-q)^k ≤ 1 := pow_le_one₀ hq1 (by linarith)
  rcases le_or_gt s 0 with h0 | h0
  · have h1 : Real.exp s ≤ 1 := Real.exp_le_one_iff.mpr h0
    have h2 : v * (1-q)^k ≤ v := mul_le_of_le_one_right hv0.le hr1
    have h3 : 0 ≤ 7 - 6*v := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h1 h3]
  · have hs : s ≤ k/Y^2 * (2/3 - k/(4*Y)) := by
      rcases hs with h | h
      · linarith
      · exact h
    set t := (k:ℝ)/Y with ht
    have ht0 : 0 ≤ t := by positivity
    set b := (k:ℝ)/Y^2 with hb
    have hb0 : 0 ≤ b := by positivity
    have hbt : b = t/Y := by rw [hb, ht]; field_simp
    have hg : k/(4*Y) = t/4 := by rw [ht]; field_simp
    rw [hg] at hs
    set g := 2/3 - t/4 with hgd
    have hg0 : 0 < g := by
      by_contra hc
      have := mul_nonneg hb0 (neg_nonneg.mpr (not_lt.mp hc))
      linarith
    have ht3 : t ≤ 8/3 := by linarith
    have hbt3 : b ≤ t/3 := by
      rw [hbt]; exact div_le_div_of_nonneg_left ht0 (by norm_num) hY
    have hbg : b*g ≤ 1/4 := by
      have h1 : b*g ≤ t/3*g := mul_le_mul_of_nonneg_right hbt3 hg0.le
      have h2 : t/3*g ≤ 1/4 := by rw [hgd]; nlinarith [sq_nonneg (t-4/3)]
      linarith
    -- the exponential of the stage
    have hexp : Real.exp s * (1 - b*g) ≤ 1 := by
      have h1 : Real.exp s ≤ Real.exp (b*g) := Real.exp_le_exp.mpr hs
      have h2 : 1 - b*g ≤ Real.exp (-(b*g)) := by
        have := Real.add_one_le_exp (-(b*g)); linarith
      calc
        _ ≤ Real.exp (b*g) * Real.exp (-(b*g)) :=
          mul_le_mul h1 h2 (by linarith) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    -- lower bound for v by the tangent of the exponential at 1
    have hv2 : 0.36787*(2 - 3/5*t) ≤ v := by
      have h1 : Real.exp (-(3/5*t)) ≤ v := by
        have h2 : (1+e)^k ≤ Real.exp (3/5*t) := by
          calc
            _ ≤ (Real.exp e)^k := pow_le_pow_left₀ (by positivity)
              (by linarith [Real.add_one_le_exp e]) k
            _ = Real.exp (3/5*t) := by
              rw [← Real.exp_natCast_mul]; congr 1; rw [he, ht]; field_simp
        rw [hv, inv_pow, Real.exp_neg]
        exact inv_anti₀ (by positivity) h2
      have h2 : Real.exp (-1) * (2 - 3/5*t) ≤ Real.exp (-(3/5*t)) := by
        have h3 := Real.add_one_le_exp (1 - 3/5*t)
        have h4 : Real.exp (-(3/5*t)) = Real.exp (-1) * Real.exp (1 - 3/5*t) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [h4]
        exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      have h3 : 0.36787*(2 - 3/5*t) ≤ Real.exp (-1) * (2 - 3/5*t) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.exp_neg_one_gt_d9]) (by linarith)
      linarith
    -- the ratio θ/u
    set w := 27/25*b with hw
    have hw0 : 0 ≤ w := by positivity
    have hwq : w ≤ k*q := by
      have h1 : w = k*(3*e^2) := by rw [hw, hb, he]; field_simp; ring
      rw [h1, hq]
      exact mul_le_mul_of_nonneg_left (by linarith [pow_pos he0 3]) hk0
    have hrw : (1-q)^k * (1+w) ≤ 1 := by
      calc
        _ ≤ (1-q)^k * (1+q)^k := mul_le_mul_of_nonneg_left
          ((by linarith : 1+w ≤ 1+k*q).trans (one_add_mul_le_pow (by linarith) k)) hr0
        _ = (1-q^2)^k := by rw [← mul_pow]; ring
        _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
    -- the quadratic inequality
    have hquad : 7*(1+w)*g ≤ 6*v*(27/25+g) := by
      have h1 : 7*(1+w)*g ≤ 7*(1+9/25*t)*g := by
        apply mul_le_mul_of_nonneg_right _ hg0.le
        rw [hw]; linarith
      have h2 : 7*(1+9/25*t)*g ≤ 6*(0.36787*(2 - 3/5*t))*(27/25+g) := by
        rw [hgd]; nlinarith [sq_nonneg (t - 1.74)]
      have h3 : 6*(0.36787*(2 - 3/5*t))*(27/25+g) ≤ 6*v*(27/25+g) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        linarith
      linarith
    have hx : v*(1-q)^k*(1+w) ≤ v := by
      have := mul_le_mul_of_nonneg_left hrw hv0.le
      linarith
    have hfin : 7 - 6*v ≤ (7 - 6*(v*(1-q)^k))*(1-b*g) := by
      have h1 : 0 ≤ b*(6*v*(27/25+g) - 7*(1+w)*g) := mul_nonneg hb0 (by linarith)
      have h2 : 0 ≤ (1-b*g)*(v - v*(1-q)^k*(1+w)) := mul_nonneg (by linarith) (by linarith)
      have h3 : 0 ≤ (1+w)*((7 - 6*(v*(1-q)^k))*(1-b*g) - (7-6*v)) := by
        have h4 : (1+w)*((7 - 6*(v*(1-q)^k))*(1-b*g) - (7-6*v)) =
            b*(6*v*(27/25+g) - 7*(1+w)*g) + 6*((1-b*g)*(v - v*(1-q)^k*(1+w))) := by
          rw [hw]; ring
        rw [h4]; linarith
      linarith [nonneg_of_mul_nonneg_right h3 (by linarith : 0 < 1+w)]
    have h7 : 0 ≤ 7 - 6*(v*(1-q)^k) := by
      have := mul_le_of_le_one_right hv0.le hr1
      linarith
    calc
      _ ≤ Real.exp s * ((7 - 6*(v*(1-q)^k))*(1-b*g)) :=
        mul_le_mul_of_nonneg_left hfin (Real.exp_pos _).le
      _ = (7 - 6*(v*(1-q)^k)) * (Real.exp s * (1-b*g)) := by ring
      _ ≤ _ := mul_le_of_le_one_right h7 hexp

/-- **A sharper upper bound for the stage sum.** For every `n ≥ 0`,
`stageCount 0 1 n ≤ 3 * 27^n * n! * exp (6 - 2 (n+27)^(1/3))`. -/
theorem stageCount_two_shift (n : ℕ) :
    (stageCount 0 1 n : ℝ) ≤
      3 * 27^n * n.factorial * Real.exp (6 - 2 * ((n:ℝ)+27)^((1:ℝ)/3)) := by
  set y : ℕ → ℝ := fun m => ((m:ℝ)+27)^((1:ℝ)/3) with hy
  have hy3 (m : ℕ) : y m^3 = m + 27 := by
    rw [hy]
    dsimp only
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hyp (m : ℕ) : 0 ≤ y m := by rw [hy]; positivity
  have hy0 : y 0 = 3 := by
    have h := hy3 0
    refine (pow_left_inj₀ (hyp 0) (by norm_num) (show 3 ≠ 0 by norm_num)).mp ?_
    rw [h]; norm_num
  have hyge (m : ℕ) : 3 ≤ y m := by
    refine le_of_pow_le_pow_left₀ (show 3 ≠ 0 by norm_num) (hyp m) ?_
    rw [hy3]
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hepos (m : ℕ) : 0 < 3/(5*y m) := by
    have := hyge m
    positivity
  have hele (m : ℕ) : 3/(5*y m) ≤ 1/5 := by
    have := hyge m
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h := stageCount_le_of_potential n (A := 7) (D := 6) (by norm_num) (by norm_num)
    (fun m => 3/(5*y m)) (fun m => Real.exp (2*(y m - y n))) (fun m => (hepos m).le)
    (fun m => by linarith [hele m]) (fun _ => (Real.exp_pos _).le) (by simp) ?_
  · refine h.trans_eq ?_
    rw [hy0]
    have h1 : 2*(3 - y n) = 6 - 2*((n:ℝ)+27)^((1:ℝ)/3) := by rw [hy]; ring
    rw [h1]
    norm_num
    ring
  · intro m k hk hmk
    have hk0 : (0:ℝ) < k := by exact_mod_cast hk
    have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
    have hY : y (m+k)^3 = y m^3 + k := by rw [hy3, hy3]; push_cast; ring
    have hlt : y m < y (m+k) := by
      refine lt_of_pow_lt_pow_left₀ 3 (hyp _) ?_
      rw [hY]; linarith
    have hs := one_stage_two (hyge (m+k)) k (exponent_bound (hyge m) hk0 hY hlt)
    have hmono : ((1-2*(3/(5*y m)))*(1+3/(5*y m)))^k ≤
        ((1-2*(3/(5*y (m+k))))*(1+3/(5*y (m+k))))^k := by
      have h1 : 3/(5*y (m+k)) ≤ 3/(5*y m) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by linarith [hyge m]) (by linarith)
      have h2 := hepos (m+k)
      have h3 := hele m
      apply pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith))
      nlinarith
    have hden : (k:ℝ)*(k+1)/(4*y (m+k)^3) ≤ k*(k+1)/(4*((m:ℝ)+k)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      rw [hy3]; push_cast; linarith
    have hv : ((1+3/(5*y (m+k)))⁻¹)^k ≤ 1 :=
      pow_le_one₀ (inv_nonneg.mpr (by linarith [hepos (m+k)]))
        (inv_le_one_of_one_le₀ (by linarith [hepos (m+k)]))
    calc
      _ = Real.exp (-((k:ℝ)*(k+1)/(4*((m:ℝ)+k))) + 2*(y (m+k) - y m)) *
          (7 - 6*((1+3/(5*y (m+k)))⁻¹)^k) * Real.exp (2*(y m - y n)) := by
        rw [show Real.exp (2*(y (m+k) - y n)) =
          Real.exp (2*(y (m+k) - y m)) * Real.exp (2*(y m - y n)) by
            rw [← Real.exp_add]; congr 1; ring, Real.exp_add]
        ring
      _ ≤ (7 - 6*((1-2*(3/(5*y m)))*(1+3/(5*y m)))^k) * Real.exp (2*(y m - y n)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by linarith))
          (hs.trans (by linarith))
        linarith

/-- The stage sum with exponent `2`: for every `n ≥ 0`,
`stageCount 0 1 n ≤ 3 e^6 * 27^n * n! * exp (-2 n^(1/3))`. -/
theorem stageCount_two (n : ℕ) :
    (stageCount 0 1 n : ℝ) ≤
      3 * Real.exp 6 * 27^n * n.factorial * Real.exp (-2 * (n:ℝ)^((1:ℝ)/3)) := by
  refine (stageCount_two_shift n).trans ?_
  have h1 : (n:ℝ)^((1:ℝ)/3) ≤ ((n:ℝ)+27)^((1:ℝ)/3) :=
    Real.rpow_le_rpow (Nat.cast_nonneg n) (by linarith) (by norm_num)
  have h2 : Real.exp (6 - 2 * ((n:ℝ)+27)^((1:ℝ)/3)) ≤
      Real.exp 6 * Real.exp (-2 * (n:ℝ)^((1:ℝ)/3)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  refine (mul_le_mul_of_nonneg_left h2
    (show (0:ℝ) ≤ 3 * 27^n * n.factorial by positivity)).trans_eq ?_
  ring

/-- The count of cancellable permutations with exponent `2`: for every `n ≥ 0`,
`F (2n+1) ≤ 3 e^6 * (2n+1)^2 * 27^n * n! * exp (-2 n^(1/3))`. -/
theorem F_two (n : ℕ) :
    (F (2*n+1) : ℝ) ≤
      3 * Real.exp 6 * (2*n+1)^2 * 27^n * n.factorial * Real.exp (-2 * (n:ℝ)^((1:ℝ)/3)) := by
  refine (F_le_stageCount n).trans ((mul_le_mul_of_nonneg_left (stageCount_two n)
    (by positivity)).trans_eq ?_)
  ring

end StretchUpper
