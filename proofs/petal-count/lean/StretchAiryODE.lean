/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this part of the Lean proof for the petal count manuscript.
-/
import StretchAiryDefs
import StretchAirySeries
import Mathlib.Analysis.Asymptotics.SuperpolynomialDecay
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The decaying solution of Airy's equation

On `x > 0` the quotient `airyOne / airyTwo` decreases, the quotient `airyOne' / airyTwo'` of the
derivatives increases, and the first is larger than the second. Hence there is a number `airyRatio`
between them, and `airyDecay = airyOne - airyRatio * airyTwo` is positive and decreasing on `x ≥ 0`.
It decays faster than every power, with its derivative. Every solution of Airy's equation that is
bounded near `∞` is a multiple of `airyDecay`; this holds in particular for every `IsAiry A a`.
-/

namespace Stretched

open Filter Topology Asymptotics

/-! ## The two quotients -/

theorem airyTwo'_ge_one {x : ℝ} (hx : 0 ≤ x) : 1 ≤ airyTwo' x :=
  one_le_hyp (by norm_num) (by positivity)

theorem airyTwo_ge {x : ℝ} (hx : 0 ≤ x) : x ≤ airyTwo x :=
  le_mul_of_one_le_right hx (one_le_hyp (by norm_num) (by positivity))

theorem airyTwo_pos {x : ℝ} (hx : 0 < x) : 0 < airyTwo x := hx.trans_le (airyTwo_ge hx.le)

theorem airyTwo'_pos {x : ℝ} (hx : 0 ≤ x) : 0 < airyTwo' x := one_pos.trans_le (airyTwo'_ge_one hx)

theorem airyOne_div_strictAntiOn :
    StrictAntiOn (fun x ↦ airyOne x / airyTwo x) (Set.Ioi 0) := by
  have h {x : ℝ} (hx : 0 < x) :
      HasDerivAt (fun x ↦ airyOne x / airyTwo x) (-1 / airyTwo x ^ 2) x := by
    refine ((airyOne_hasDerivAt x).div (airyTwo_hasDerivAt x) (airyTwo_pos hx).ne').congr_deriv ?_
    rw [← airyOne_mul_sub x]
    ring
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun x hx ↦ (h hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  rw [(h hx).deriv]
  have := airyTwo_pos hx
  exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

theorem airyOne'_div_strictMonoOn :
    StrictMonoOn (fun x ↦ airyOne' x / airyTwo' x) (Set.Ici 0) := by
  have h {x : ℝ} (hx : 0 ≤ x) :
      HasDerivAt (fun x ↦ airyOne' x / airyTwo' x) (x / airyTwo' x ^ 2) x := by
    refine ((airyOne'_hasDerivAt x).div (airyTwo'_hasDerivAt x)
      (airyTwo'_pos hx).ne').congr_deriv ?_
    congr 1
    linear_combination x * airyOne_mul_sub x
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun x hx ↦ (h hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hx
  rw [(h hx.le).deriv]
  have := airyTwo'_pos hx.le
  positivity

/-- The quotient of the derivatives is always below the quotient of the solutions. -/
theorem airyOne'_div_lt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    airyOne' x / airyTwo' x < airyOne y / airyTwo y := by
  have hm : 0 < max x y := lt_max_of_lt_right hy
  calc airyOne' x / airyTwo' x
      ≤ airyOne' (max x y) / airyTwo' (max x y) :=
        airyOne'_div_strictMonoOn.monotoneOn hx hm.le (le_max_left x y)
    _ < airyOne (max x y) / airyTwo (max x y) := by
        rw [div_lt_div_iff₀ (airyTwo'_pos hm.le) (airyTwo_pos hm)]
        linarith [airyOne_mul_sub (max x y)]
    _ ≤ airyOne y / airyTwo y := airyOne_div_strictAntiOn.antitoneOn hy hm (le_max_right x y)

/-- The infimum of `airyOne / airyTwo` on `(0, ∞)`. The quotient decreases, so this is also its
limit at `∞`. -/
noncomputable def airyRatio : ℝ := sInf ((fun x ↦ airyOne x / airyTwo x) '' Set.Ioi 0)

theorem airyRatio_lt {x : ℝ} (hx : 0 < x) : airyRatio < airyOne x / airyTwo x := by
  have hx' : 0 < x + 1 := by linarith
  have hb : BddBelow ((fun x ↦ airyOne x / airyTwo x) '' Set.Ioi 0) := by
    refine ⟨airyOne' 0 / airyTwo' 0, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (airyOne'_div_lt le_rfl hy).le
  exact (csInf_le hb ⟨x + 1, hx', rfl⟩).trans_lt (airyOne_div_strictAntiOn hx hx' (lt_add_one x))

theorem lt_airyRatio {x : ℝ} (hx : 0 ≤ x) : airyOne' x / airyTwo' x < airyRatio := by
  have hx' : 0 ≤ x + 1 := by linarith
  refine (airyOne'_div_strictMonoOn hx hx' (lt_add_one x)).trans_le
    (le_csInf (Set.nonempty_Ioi.image _) ?_)
  rintro _ ⟨y, hy, rfl⟩
  exact (airyOne'_div_lt hx' hy).le

/-! ## The decaying solution -/

/-- The solution of Airy's equation with value `1` at `0` that decays at `∞`. -/
noncomputable def airyDecay (x : ℝ) : ℝ := airyOne x - airyRatio * airyTwo x

/-- The derivative of `airyDecay`. -/
noncomputable def airyDecay' (x : ℝ) : ℝ := airyOne' x - airyRatio * airyTwo' x

theorem airyDecay_hasDerivAt (x : ℝ) : HasDerivAt airyDecay (airyDecay' x) x :=
  (airyOne_hasDerivAt x).sub ((airyTwo_hasDerivAt x).const_mul _)

theorem airyDecay'_hasDerivAt (x : ℝ) : HasDerivAt airyDecay' (x * airyDecay x) x := by
  refine ((airyOne'_hasDerivAt x).sub ((airyTwo'_hasDerivAt x).const_mul _)).congr_deriv ?_
  rw [airyDecay]
  ring

theorem airyDecay_zero : airyDecay 0 = 1 := by simp [airyDecay, airyOne, airyTwo, hyp_zero]

theorem airyDecay_pos_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 < airyDecay x := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [airyDecay_zero]
    exact one_pos
  · exact sub_pos.mpr ((lt_div_iff₀ (airyTwo_pos hx)).mp (airyRatio_lt hx))

theorem airyDecay'_neg {x : ℝ} (hx : 0 ≤ x) : airyDecay' x < 0 :=
  sub_neg.mpr ((div_lt_iff₀ (airyTwo'_pos hx)).mp (lt_airyRatio hx))

/-- The Wronskian of `airyDecay` and `airyTwo` splits `1` into two positive parts. -/
theorem airyDecay_wronskian (x : ℝ) :
    airyDecay x * airyTwo' x + -airyDecay' x * airyTwo x = 1 := by
  rw [airyDecay, airyDecay']
  linear_combination airyOne_mul_sub x

theorem airyDecay_le {x : ℝ} (hx : 0 ≤ x) : airyDecay x ≤ 1 / airyTwo' x := by
  rw [le_div_iff₀ (airyTwo'_pos hx)]
  have := mul_nonneg (neg_nonneg.mpr (airyDecay'_neg hx).le) (hx.trans (airyTwo_ge hx))
  linarith [airyDecay_wronskian x]

theorem neg_airyDecay'_le {x : ℝ} (hx : 0 < x) : -airyDecay' x ≤ 1 / airyTwo x := by
  rw [le_div_iff₀ (airyTwo_pos hx)]
  have := mul_nonneg (airyDecay_pos_of_nonneg hx.le).le (airyTwo'_pos hx.le).le
  linarith [airyDecay_wronskian x]

/-! ## Decay faster than every power -/

/-- The functions `hyp c (x ^ 3 / 9)` grow faster than every power. -/
theorem tendsto_pow_div_hyp {c : ℝ} (hc : 0 < c) (n : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ n * (1 / hyp c (x ^ 3 / 9))) atTop (𝓝 0) := by
  have hC := hypCoeff_pos hc (n + 1)
  have hlim : Tendsto (fun x : ℝ ↦ 9 ^ (n + 1) / hypCoeff c (n + 1) * x⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (9 ^ (n + 1) / hypCoeff c (n + 1) : ℝ)
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop 0] with x hx
    have := one_pos.trans_le (one_le_hyp hc (z := x ^ 3 / 9) (by positivity))
    positivity
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have hx0 : 0 < x := by linarith
    have h1 := one_pos.trans_le (one_le_hyp hc (z := x ^ 3 / 9) (by positivity))
    have h2 : hypCoeff c (n + 1) * (x ^ 3 / 9) ^ (n + 1) ≤ hyp c (x ^ 3 / 9) := by
      simpa using sum_le_hyp hc (z := x ^ 3 / 9) (by positivity) {n + 1}
    have h3 : x ^ (n + 1) ≤ (x ^ 3) ^ (n + 1) := by
      gcongr
      exact le_self_pow₀ hx (by norm_num)
    rw [mul_one_div, div_le_iff₀ h1]
    calc x ^ n = x ^ (n + 1) * x⁻¹ := by rw [pow_succ, mul_inv_cancel_right₀ hx0.ne']
      _ ≤ (x ^ 3) ^ (n + 1) * x⁻¹ := by gcongr
      _ = 9 ^ (n + 1) / hypCoeff c (n + 1) * x⁻¹ *
          (hypCoeff c (n + 1) * (x ^ 3 / 9) ^ (n + 1)) := by
        rw [div_pow]
        field_simp
      _ ≤ _ := by gcongr

theorem airyDecay_superpolynomialDecay : SuperpolynomialDecay atTop id airyDecay := by
  intro n
  refine squeeze_zero' ?_ ?_ (tendsto_pow_div_hyp (c := 1 / 3) (by norm_num) n)
  all_goals filter_upwards [eventually_ge_atTop 0] with x hx
  · exact mul_nonneg (pow_nonneg hx n) (airyDecay_pos_of_nonneg hx).le
  · exact mul_le_mul_of_nonneg_left (airyDecay_le hx) (pow_nonneg hx n)

theorem airyDecay'_superpolynomialDecay : SuperpolynomialDecay atTop id airyDecay' := by
  intro n
  rw [← neg_zero, ← tendsto_neg_iff]
  refine squeeze_zero' ?_ ?_ (tendsto_pow_div_hyp (c := 4 / 3) (by norm_num) n)
  all_goals filter_upwards [eventually_ge_atTop 1] with x hx
  · have := mul_nonneg (pow_nonneg (by linarith : 0 ≤ x) n)
      (neg_nonneg.mpr (airyDecay'_neg (by linarith : 0 ≤ x)).le)
    simpa using this
  · have hx0 : 0 < x := by linarith
    have h1 := one_pos.trans_le (one_le_hyp (c := 4 / 3) (by norm_num) (z := x ^ 3 / 9)
      (by positivity))
    rw [id, ← mul_neg]
    refine mul_le_mul_of_nonneg_left ((neg_airyDecay'_le hx0).trans ?_) (by positivity)
    exact one_div_le_one_div_of_le h1 (le_mul_of_one_le_left h1.le hx)

/-! ## All bounded solutions -/

/-- A solution of Airy's equation that is bounded near `∞` is a multiple of `airyDecay`. -/
theorem eq_airyDecay_of_bounded {u u' : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (u' x) x)
    (hu' : ∀ x, HasDerivAt u' (x * u x) x) {a C : ℝ} (hC : ∀ x, a ≤ x → |u x| ≤ C) (x : ℝ) :
    u x = u 0 * airyDecay x := by
  have e (y : ℝ) : u y = u 0 * airyDecay y + (u' 0 + u 0 * airyRatio) * airyTwo y := by
    rw [airy_eq_combination hu hu' y, airyDecay]
    ring
  suffices h : u' 0 + u 0 * airyRatio = 0 by rw [e x, h, zero_mul, add_zero]
  by_contra hr
  set r := u' 0 + u 0 * airyRatio
  have hr' : 0 < |r| := abs_pos.mpr hr
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC a le_rfl)
  set y := max a 0 + (C + |u 0| + 1) / |r|
  have hy0 : 0 ≤ y := by positivity
  have h1 : |u 0 * airyDecay y| ≤ |u 0| := by
    rw [abs_mul, abs_of_pos (airyDecay_pos_of_nonneg hy0)]
    refine mul_le_of_le_one_right (abs_nonneg _) ((airyDecay_le hy0).trans ?_)
    exact div_le_one_of_le₀ (airyTwo'_ge_one hy0) (airyTwo'_pos hy0).le
  have h2 : C + |u 0| + 1 ≤ |r * airyTwo y| := by
    rw [abs_mul, abs_of_nonneg (hy0.trans (airyTwo_ge hy0)), ← div_le_iff₀' hr']
    exact (le_add_of_nonneg_left (le_max_right a 0)).trans (airyTwo_ge hy0)
  have h3 : |r * airyTwo y| ≤ |u y| + |u 0 * airyDecay y| := by
    rw [show r * airyTwo y = u y - u 0 * airyDecay y by rw [e y]; ring]
    exact abs_sub _ _
  linarith [hC y ((le_max_left a 0).trans (le_add_of_nonneg_right (by positivity)))]

namespace IsAiry

variable {A : ℝ → ℝ} {a : ℝ}

theorem hasDerivAt (h : IsAiry A a) (x : ℝ) : HasDerivAt A (deriv A x) x :=
  (h.smooth.differentiable (by norm_num) x).hasDerivAt

theorem hasDerivAt_deriv (h : IsAiry A a) (x : ℝ) : HasDerivAt (deriv A) (x * A x) x := by
  rw [← h.equation x]
  exact ((h.smooth.iterate_deriv' 2 1).differentiable (by norm_num) x).hasDerivAt

/-- Every function as in `IsAiry` is a multiple of `airyDecay`. -/
theorem eq_airyDecay (h : IsAiry A a) (x : ℝ) : A x = A 0 * airyDecay x := by
  obtain ⟨C, hC⟩ := h.bounded
  refine eq_airyDecay_of_bounded (a := a) (C := C) h.hasDerivAt h.hasDerivAt_deriv (fun y hy ↦ ?_) x
  rw [abs_of_nonneg]
  · exact hC y hy
  · rcases hy.eq_or_lt with rfl | hy
    exacts [h.zero.ge, (h.pos y hy).le]

theorem pos_zero (h : IsAiry A a) : 0 < A 0 := by
  have h1 := h.pos (max a 0 + 1) ((le_max_left a 0).trans_lt (lt_add_one _))
  rw [h.eq_airyDecay] at h1
  exact pos_of_mul_pos_left h1 (airyDecay_pos_of_nonneg (by positivity)).le

theorem deriv_eq (h : IsAiry A a) (x : ℝ) : deriv A x = A 0 * airyDecay' x := by
  rw [show A = fun x ↦ A 0 * airyDecay x from funext h.eq_airyDecay]
  simpa [airyDecay_zero] using ((airyDecay_hasDerivAt x).const_mul (A 0)).deriv

theorem superpolynomialDecay (h : IsAiry A a) : SuperpolynomialDecay atTop id A := by
  rw [show A = fun x ↦ A 0 * airyDecay x from funext h.eq_airyDecay]
  exact airyDecay_superpolynomialDecay.const_mul _

theorem superpolynomialDecay_deriv (h : IsAiry A a) :
    SuperpolynomialDecay atTop id (deriv A) := by
  rw [show deriv A = fun x ↦ A 0 * airyDecay' x from funext h.deriv_eq]
  exact airyDecay'_superpolynomialDecay.const_mul _

end IsAiry

end Stretched
