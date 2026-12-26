/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this part of the Lean proof for the petal count manuscript.
-/
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The entire solutions of Airy's equation

For `c > 0` let `hyp c z = ∑ z ^ k / (k! * c * (c + 1) * ⋯ * (c + k - 1))`, the confluent
hypergeometric limit function `₀F₁`. Two identities between the coefficients give the derivative
`(hyp c)' = hyp (c + 1) / c` and a relation between `hyp c`, `hyp (c + 1)` and `hyp (c + 2)`. They
show that `airyOne x = hyp (2 / 3) (x ^ 3 / 9)` and `airyTwo x = x * hyp (4 / 3) (x ^ 3 / 9)` solve
`y'' = x * y` with the initial values `(1, 0)` and `(0, 1)` at `0`. Wronskians are constant, so
every solution is a combination of these two. The file also bounds the tail of `hyp`, which makes
rational enclosures of the solutions possible.
-/

namespace Stretched

/-! ## The coefficients -/

/-- The coefficient `1 / (k! * c * (c + 1) * ⋯ * (c + k - 1))` of `hyp c`. -/
noncomputable def hypCoeff (c : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => hypCoeff c k / ((k + 1) * (c + k))

theorem hypCoeff_pos {c : ℝ} (hc : 0 < c) (k : ℕ) : 0 < hypCoeff c k := by
  induction k with
  | zero => exact one_pos
  | succ k ih => rw [hypCoeff]; positivity

/-- The coefficients of the derivative. -/
theorem hypCoeff_succ {c : ℝ} (hc : 0 < c) (k : ℕ) :
    hypCoeff c (k + 1) * (k + 1) = hypCoeff (c + 1) k / c := by
  induction k with
  | zero => simp [hypCoeff]
  | succ k ih =>
    have h : hypCoeff c (k + 1 + 1) =
        hypCoeff c (k + 1) / (((k + 1 : ℕ) + 1) * (c + (k + 1 : ℕ))) := rfl
    rw [h, eq_div_of_mul_eq (by positivity) ih, hypCoeff]
    push_cast
    field_simp
    ring

/-- Raising the parameter by one multiplies the `k`-th coefficient by `c / (c + k)`. -/
theorem hypCoeff_param {c : ℝ} (hc : 0 < c) (k : ℕ) :
    hypCoeff c k * c = hypCoeff (c + 1) k * (c + k) := by
  induction k with
  | zero => simp [hypCoeff]
  | succ k ih =>
    rw [hypCoeff, hypCoeff, div_mul_eq_mul_div, ih]
    push_cast
    field_simp
    ring

/-- The relation between three neighbouring parameters. -/
theorem hypCoeff_contiguous {c : ℝ} (hc : 0 < c) (k : ℕ) :
    hypCoeff c (k + 1) = hypCoeff (c + 1) (k + 1) + hypCoeff (c + 2) k / (c * (c + 1)) := by
  have h1 := hypCoeff_param hc (k + 1)
  have h2 := hypCoeff_succ (c := c + 1) (by linarith) k
  rw [show c + 1 + 1 = c + 2 by ring, eq_div_iff (by linarith)] at h2
  push_cast at h1
  field_simp
  linear_combination (c + 1) * h1 + h2

theorem hypCoeff_le {c : ℝ} (hc : 0 < c) (k : ℕ) : hypCoeff c k ≤ (1 / c) ^ k / k.factorial := by
  induction k with
  | zero => simp [hypCoeff]
  | succ k ih =>
    have h : (1 / c) ^ (k + 1) / (k + 1).factorial = (1 / c) ^ k / k.factorial / ((k + 1) * c) := by
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      field_simp
    rw [hypCoeff, h]
    gcongr
    linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]

/-! ## The function and its derivative -/

/-- The confluent hypergeometric limit function with parameter `c`. -/
noncomputable def hyp (c z : ℝ) : ℝ := ∑' k, hypCoeff c k * z ^ k

theorem hyp_summable {c : ℝ} (hc : 0 < c) (z : ℝ) : Summable fun k ↦ hypCoeff c k * z ^ k := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial (1 / c * |z|)) fun k ↦ ?_
  rw [norm_mul, norm_pow, Real.norm_of_nonneg (hypCoeff_pos hc k).le, Real.norm_eq_abs, mul_pow,
    mul_div_right_comm]
  gcongr
  exact hypCoeff_le hc k

theorem hyp_zero (c : ℝ) : hyp c 0 = 1 := by
  rw [hyp, tsum_eq_single 0 fun k hk ↦ by simp [hk]]
  simp [hypCoeff]

/-- The derivative of `hyp c` is `hyp (c + 1) / c`. -/
theorem hyp_hasDerivAt {c : ℝ} (hc : 0 < c) (z : ℝ) : HasDerivAt (hyp c) (hyp (c + 1) z / c) z := by
  have e (w : ℝ) (k : ℕ) : hypCoeff c (k + 1) * (((k + 1 : ℕ) : ℝ) * w ^ (k + 1 - 1)) =
      hypCoeff (c + 1) k * w ^ k / c := by
    rw [Nat.add_sub_cancel, ← mul_assoc, Nat.cast_succ, hypCoeff_succ hc]
    ring
  have hs (w : ℝ) : Summable fun k : ℕ ↦ hypCoeff c k * ((k : ℝ) * w ^ (k - 1)) := by
    rw [← summable_nat_add_iff 1]
    simpa only [e] using (hyp_summable (c := c + 1) (by linarith) w).div_const c
  have h := hasDerivAt_tsum_of_isPreconnected (g := fun k y ↦ hypCoeff c k * y ^ k)
    (g' := fun k y ↦ hypCoeff c k * ((k : ℝ) * y ^ (k - 1))) (hs (|z| + 1))
    (t := Metric.ball 0 (|z| + 1)) (y₀ := 0) (y := z) Metric.isOpen_ball
    (convex_ball _ _).isPreconnected (fun k y _ ↦ (hasDerivAt_pow k y).const_mul _) ?_ ?_
    (hyp_summable hc 0) ?_
  · refine h.congr_deriv ?_
    rw [(hs z).tsum_eq_zero_add]
    simp only [e, tsum_div_const]
    simp [hyp]
  · intro k y hy
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hy
    rw [norm_mul, norm_mul, norm_pow, Real.norm_of_nonneg (hypCoeff_pos hc k).le, Real.norm_natCast,
      Real.norm_eq_abs]
    have := (hypCoeff_pos hc k).le
    gcongr
  · exact Metric.mem_ball_self (by positivity)
  · rw [mem_ball_zero_iff, Real.norm_eq_abs]
    linarith

/-- The relation of `hyp c`, `hyp (c + 1)` and `hyp (c + 2)`. -/
theorem hyp_contiguous {c : ℝ} (hc : 0 < c) (z : ℝ) :
    hyp c z = hyp (c + 1) z + z * hyp (c + 2) z / (c * (c + 1)) := by
  have h1 := hyp_summable (c := c + 1) (by linarith) z
  have h2 := hyp_summable (c := c + 2) (by linarith) z
  rw [hyp, (hyp_summable hc z).tsum_eq_zero_add, hyp, h1.tsum_eq_zero_add, hyp, add_assoc]
  congr 1
  rw [← tsum_mul_left, ← tsum_div_const, ← Summable.tsum_add ((summable_nat_add_iff 1).mpr h1)
    ((h2.mul_left z).div_const _)]
  congr 1 with k
  rw [hypCoeff_contiguous hc]
  ring

/-- For nonnegative arguments the function is at least each of its partial sums. -/
theorem sum_le_hyp {c z : ℝ} (hc : 0 < c) (hz : 0 ≤ z) (s : Finset ℕ) :
    ∑ k ∈ s, hypCoeff c k * z ^ k ≤ hyp c z :=
  (hyp_summable hc z).sum_le_tsum s fun k _ ↦ mul_nonneg (hypCoeff_pos hc k).le (pow_nonneg hz k)

theorem one_le_hyp {c z : ℝ} (hc : 0 < c) (hz : 0 ≤ z) : 1 ≤ hyp c z := by
  simpa [hypCoeff] using sum_le_hyp hc hz {0}

/-- Once the terms are halved at each step the tail is at most twice its first term. -/
theorem hyp_tail {c z : ℝ} (hc : 0 < c) (K : ℕ) (hz : 2 * |z| ≤ (K + 1) * (c + K)) :
    |hyp c z - ∑ k ∈ Finset.range K, hypCoeff c k * z ^ k| ≤ 2 * (hypCoeff c K * |z| ^ K) := by
  have hb (j : ℕ) : ‖hypCoeff c (j + K) * z ^ (j + K)‖ ≤ hypCoeff c K * |z| ^ K * (1 / 2) ^ j := by
    rw [norm_mul, norm_pow, Real.norm_of_nonneg (hypCoeff_pos hc _).le, Real.norm_eq_abs]
    induction j with
    | zero => simp
    | succ j ih =>
      have hp := hypCoeff_pos hc (j + K)
      have h : |z| / (((j + K : ℕ) + 1) * (c + (j + K : ℕ))) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have : ((K : ℝ) + 1) * (c + K) ≤ ((j + K : ℕ) + 1) * (c + (j + K : ℕ)) := by
          push_cast
          gcongr <;> linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
        linarith
      calc hypCoeff c (j + 1 + K) * |z| ^ (j + 1 + K)
          = hypCoeff c (j + K) * |z| ^ (j + K) *
              (|z| / (((j + K : ℕ) + 1) * (c + (j + K : ℕ)))) := by
            rw [show j + 1 + K = j + K + 1 by ring, hypCoeff]
            ring
        _ ≤ hypCoeff c K * |z| ^ K * (1 / 2) ^ j * (1 / 2) := by
            have := (hypCoeff_pos hc K).le
            gcongr
        _ = _ := by ring
  rw [hyp, ← (hyp_summable hc z).sum_add_tsum_nat_add K, add_sub_cancel_left]
  have h2 : HasSum (fun j : ℕ ↦ hypCoeff c K * |z| ^ K * (1 / 2) ^ j)
      (hypCoeff c K * |z| ^ K * 2) := hasSum_geometric_two.mul_left _
  rw [mul_comm 2]
  exact tsum_of_norm_bounded h2 hb

/-- An upper bound of `hyp` from a partial sum. -/
theorem hyp_le {c z B : ℝ} (hc : 0 < c) (K : ℕ) (hz : 2 * |z| ≤ (K + 1) * (c + K))
    (h : ∑ k ∈ Finset.range K, hypCoeff c k * z ^ k + 2 * (hypCoeff c K * |z| ^ K) ≤ B) :
    hyp c z ≤ B := by
  linarith [(abs_le.mp (hyp_tail hc K hz)).2]

/-- A lower bound of `hyp` from a partial sum. -/
theorem le_hyp {c z B : ℝ} (hc : 0 < c) (K : ℕ) (hz : 2 * |z| ≤ (K + 1) * (c + K))
    (h : B ≤ ∑ k ∈ Finset.range K, hypCoeff c k * z ^ k - 2 * (hypCoeff c K * |z| ^ K)) :
    B ≤ hyp c z := by
  linarith [(abs_le.mp (hyp_tail hc K hz)).1]

/-! ## The two solutions -/

/-- The entire solution of `y'' = x * y` with `y 0 = 1`, `y' 0 = 0`. -/
noncomputable def airyOne (x : ℝ) : ℝ := hyp (2 / 3) (x ^ 3 / 9)

/-- The derivative of `airyOne`. -/
noncomputable def airyOne' (x : ℝ) : ℝ := x ^ 2 / 2 * hyp (5 / 3) (x ^ 3 / 9)

/-- The entire solution of `y'' = x * y` with `y 0 = 0`, `y' 0 = 1`. -/
noncomputable def airyTwo (x : ℝ) : ℝ := x * hyp (4 / 3) (x ^ 3 / 9)

/-- The derivative of `airyTwo`. -/
noncomputable def airyTwo' (x : ℝ) : ℝ := hyp (1 / 3) (x ^ 3 / 9)

theorem hyp_cube_hasDerivAt {c : ℝ} (hc : 0 < c) (x : ℝ) :
    HasDerivAt (fun y ↦ hyp c (y ^ 3 / 9)) (x ^ 2 / (3 * c) * hyp (c + 1) (x ^ 3 / 9)) x := by
  have h := (hyp_hasDerivAt hc (x ^ 3 / 9)).comp x ((hasDerivAt_pow 3 x).div_const 9)
  refine h.congr_deriv ?_
  push_cast
  field_simp
  ring

theorem airyOne_hasDerivAt (x : ℝ) : HasDerivAt airyOne (airyOne' x) x := by
  refine (hyp_cube_hasDerivAt (c := 2 / 3) (by norm_num) x).congr_deriv ?_
  rw [airyOne']
  norm_num

theorem airyTwo'_hasDerivAt (x : ℝ) : HasDerivAt airyTwo' (x * airyTwo x) x := by
  refine (hyp_cube_hasDerivAt (c := 1 / 3) (by norm_num) x).congr_deriv ?_
  rw [airyTwo]
  norm_num
  ring

theorem airyOne'_hasDerivAt (x : ℝ) : HasDerivAt airyOne' (x * airyOne x) x := by
  have h := ((hasDerivAt_pow 2 x).div_const 2).mul
    (hyp_cube_hasDerivAt (c := 5 / 3) (by norm_num) x)
  refine h.congr_deriv ?_
  rw [airyOne, hyp_contiguous (c := 2 / 3) (by norm_num)]
  norm_num
  ring

theorem airyTwo_hasDerivAt (x : ℝ) : HasDerivAt airyTwo (airyTwo' x) x := by
  have h := (hasDerivAt_id x).mul (hyp_cube_hasDerivAt (c := 4 / 3) (by norm_num) x)
  refine h.congr_deriv ?_
  rw [airyTwo', hyp_contiguous (c := 1 / 3) (by norm_num)]
  norm_num
  ring

/-! ## The Wronskian -/

/-- The Wronskian of two solutions of Airy's equation is constant. -/
theorem airy_wronskian {u u' v v' : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (u' x) x)
    (hu' : ∀ x, HasDerivAt u' (x * u x) x) (hv : ∀ x, HasDerivAt v (v' x) x)
    (hv' : ∀ x, HasDerivAt v' (x * v x) x) (x y : ℝ) :
    u x * v' x - u' x * v x = u y * v' y - u' y * v y := by
  have h (x : ℝ) : HasDerivAt (fun x ↦ u x * v' x - u' x * v x) 0 x := by
    refine (((hu x).mul (hv' x)).sub ((hu' x).mul (hv x))).congr_deriv ?_
    ring
  exact is_const_of_deriv_eq_zero (fun x ↦ (h x).differentiableAt) (fun x ↦ (h x).deriv) x y

theorem airyOne_mul_sub (x : ℝ) : airyOne x * airyTwo' x - airyOne' x * airyTwo x = 1 := by
  rw [airy_wronskian airyOne_hasDerivAt airyOne'_hasDerivAt airyTwo_hasDerivAt airyTwo'_hasDerivAt
    x 0]
  simp [airyOne, airyOne', airyTwo, airyTwo', hyp_zero]

/-- Every solution of Airy's equation is a combination of `airyOne` and `airyTwo`. -/
theorem airy_eq_combination {u u' : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (u' x) x)
    (hu' : ∀ x, HasDerivAt u' (x * u x) x) (x : ℝ) : u x = u 0 * airyOne x + u' 0 * airyTwo x := by
  have h1 := airy_wronskian hu hu' airyOne_hasDerivAt airyOne'_hasDerivAt x 0
  have h2 := airy_wronskian hu hu' airyTwo_hasDerivAt airyTwo'_hasDerivAt x 0
  simp only [airyOne, airyOne', airyTwo, airyTwo', hyp_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, mul_one, mul_zero, zero_sub, sub_zero] at h1 h2
  have h3 := airyOne_mul_sub x
  simp only [airyOne, airyOne', airyTwo, airyTwo'] at h3 ⊢
  linear_combination (-u x) * h3 + hyp (2 / 3) (x ^ 3 / 9) * h2 -
    x * hyp (4 / 3) (x ^ 3 / 9) * h1

end Stretched
