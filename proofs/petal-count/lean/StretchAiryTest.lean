/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this part of the Lean proof for the petal count manuscript.
-/
import StretchAiryZero
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.IntervalCases

/-!
# Test functions from the Airy function

Let `A` be the decaying solution of Airy's equation and `a` its largest zero. For `0 < lam < -a`
a shift of `A` plus a small constant is a strict supersolution (`super_of_airy`). For `-a < lam` the
function `f + ρ * f ^ 2 - ε * x` with `f x = A (x + a)` is a strict subsolution that is positive only
on a bounded part of the half line (`sub_of_airy`). The square gives strict slack at `x = 0`, where `f` vanishes, and the linear term
cuts off the tail.
-/

namespace Stretched

open Filter Topology Asymptotics

/-! ## Decay of the shifted function and its derivatives -/

/-- A continuous function that decays faster than every power has bounded weighted shifts. -/
theorem exists_weighted_bound {h : ℝ → ℝ} (hc : Continuous h)
    (hd : SuperpolynomialDecay atTop id h) (b : ℝ) (k : ℕ) :
    ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → (1 + x) ^ k * |h (x - b)| ≤ C := by
  have h1 := (hd.polynomial_mul ((Polynomial.X + Polynomial.C (1 + b)) ^ k) 0).comp
    (tendsto_atTop_add_const_right atTop (-b) tendsto_id)
  have h2 : Tendsto (fun x ↦ (1 + x) ^ k * h (x - b)) atTop (𝓝 0) := by
    refine h1.congr fun x ↦ ?_
    simp only [Function.comp_apply, id, pow_zero, one_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C]
    ring_nf
  obtain ⟨X, hX⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp h2) 1 one_pos)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := X)).exists_bound_of_continuousOn
    (f := fun x ↦ (1 + x) ^ k * h (x - b)) (by fun_prop)
  refine ⟨max C 1, fun x hx ↦ ?_⟩
  have e : (1 + x) ^ k * |h (x - b)| = ‖(1 + x) ^ k * h (x - b)‖ := by
    rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
  rw [e]
  rcases le_total x X with h | h
  · exact (hC x ⟨hx, h⟩).trans (le_max_left _ _)
  · simpa using (hX x h).le.trans (le_max_right C 1)

namespace IsAiry

variable {A : ℝ → ℝ} {a : ℝ}

/-- The first derivatives of the Airy function decay faster than every power. -/
theorem superpolynomialDecay_iteratedDeriv (h : IsAiry A a) {i : ℕ} (hi : i ≤ 3) :
    SuperpolynomialDecay atTop id (iteratedDeriv i A) := by
  have h0 := h.superpolynomialDecay
  have h1 := h.superpolynomialDecay_deriv
  have e2 : iteratedDeriv 2 A = fun x ↦ x * A x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact funext h.equation
  interval_cases i
  · simpa using h0
  · simpa using h1
  · rw [e2]
    exact h0.param_mul
  · have e3 : iteratedDeriv 3 A = A + fun x ↦ x * deriv A x := by
      rw [iteratedDeriv_succ, e2]
      refine funext fun x ↦ (((hasDerivAt_id x).mul (h.hasDerivAt x)).congr_deriv ?_).deriv
      simp
    rw [e3]
    exact h0.add h1.param_mul

/-- The slope at the largest zero is positive. -/
theorem deriv_zero_pos (h : IsAiry A a) : 0 < deriv A a := by
  by_contra! h1
  have h2 : StrictAntiOn (deriv A) (Set.Icc a 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc a 0)
      (fun x _ ↦ (h.hasDerivAt_deriv x).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [h.equation]
    exact mul_neg_of_neg_of_pos hx.2 (h.pos x hx.1)
  have h3 : StrictAntiOn A (Set.Icc a 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc a 0)
      (fun x _ ↦ (h.hasDerivAt x).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    exact (h2 (Set.left_mem_Icc.mpr h.neg.le) (Set.Ioo_subset_Icc_self hx) hx.1).trans_le h1
  have h4 := h3 (Set.left_mem_Icc.mpr h.neg.le) (Set.right_mem_Icc.mpr h.neg.le) h.neg
  exact (h4.trans_eq h.zero).not_gt h.pos_zero

end IsAiry

/-! ## The supersolution -/

/-- For `0 < lam < -a` there is a strict supersolution: a shift of `A` plus a constant. -/
theorem super_of_airy {A : ℝ → ℝ} {a lam : ℝ} (h : IsAiry A a) (h0 : 0 < lam) (hlam : lam < -a) :
    ∃ f, Super lam f := by
  obtain ⟨μ, hμ, hμa⟩ := exists_between hlam
  have hpos {x : ℝ} (hx : 0 ≤ x) : 0 < A (x - μ) := h.pos _ (by linarith)
  have hAc : Continuous A := h.smooth.continuous
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_Icc (a := 0) (b := lam + 1)).exists_isMinOn
    (Set.nonempty_Icc.mpr (by linarith)) (f := fun x ↦ A (x - μ)) (by fun_prop)
  set m := A (x₀ - μ)
  have hm : 0 < m := hpos hx₀.1
  set δ := (μ - lam) * m / 2
  have hδ : 0 < δ := div_pos (mul_pos (sub_pos.mpr hμ) hm) two_pos
  set η := δ / lam
  have hη : 0 < η := div_pos hδ h0
  have hηδ : η * lam = δ := div_mul_cancel₀ _ h0.ne'
  refine ⟨fun x ↦ A (x - μ) + η, ?_, ⟨η, hη, fun k i hi ↦ ?_⟩, ⟨η, hη, fun x hx ↦ ?_⟩,
    ⟨min δ η / (lam + 2), by positivity, fun x hx ↦ ?_⟩⟩
  · exact (h.smooth.comp (contDiff_id.sub contDiff_const)).add contDiff_const
  · simp only [add_sub_cancel_right, iteratedDeriv_comp_sub_const]
    exact exists_weighted_bound (h.smooth.continuous_iteratedDeriv i (by exact_mod_cast hi))
      (h.superpolynomialDecay_iteratedDeriv hi) μ k
  · linarith [hpos hx]
  · have e1 : deriv (fun x ↦ A (x - μ) + η) = fun x ↦ deriv A (x - μ) :=
      funext fun x ↦ (((h.hasDerivAt _).comp_sub_const x μ).add_const η).deriv
    have e2 : deriv (fun x ↦ deriv A (x - μ)) x = (x - μ) * A (x - μ) :=
      ((h.hasDerivAt_deriv _).comp_sub_const x μ).deriv
    rw [e1, e2]
    suffices hs : min δ η / (lam + 2) * (1 + x) ≤ (μ - lam) * A (x - μ) + η * (x - lam) by
      linear_combination hs
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    rcases le_total x (lam + 1) with hx1 | hx1
    · have h1 : (μ - lam) * m ≤ (μ - lam) * A (x - μ) :=
        mul_le_mul_of_nonneg_left (hmin ⟨hx, hx1⟩) (sub_pos.mpr hμ).le
      have h2 : δ ≤ (μ - lam) * A (x - μ) + η * (x - lam) := by
        have := mul_nonneg hη.le hx
        have : 2 * δ = (μ - lam) * m := mul_div_cancel₀ _ two_ne_zero
        linarith
      calc min δ η * (1 + x) ≤ δ * (lam + 2) :=
            mul_le_mul (min_le_left _ _) (by linarith) (by linarith) hδ.le
        _ ≤ _ := by gcongr
    · have h1 := mul_nonneg (sub_pos.mpr hμ).le (hpos hx).le
      calc min δ η * (1 + x) ≤ η * ((x - lam) * (lam + 2)) :=
            mul_le_mul (min_le_right _ _) (by nlinarith) (by linarith) hη.le
        _ ≤ ((μ - lam) * A (x - μ) + η * (x - lam)) * (lam + 2) := by
            rw [← mul_assoc]
            gcongr
            linarith

/-! ## The subsolution -/

/-- The second derivative of the test function of `sub_of_airy`. -/
theorem IsAiry.deriv_deriv_test {A : ℝ → ℝ} {a : ℝ} (h : IsAiry A a) (ρ ε x : ℝ) :
    deriv (deriv fun x ↦ A (x + a) + ρ * A (x + a) ^ 2 - ε * x) x =
      (x + a) * A (x + a) + ρ * (2 * deriv A (x + a) ^ 2 + 2 * (x + a) * A (x + a) ^ 2) := by
  have h0 (y : ℝ) := (h.hasDerivAt (y + a)).comp_add_const y a
  have h1 (y : ℝ) := (h.hasDerivAt_deriv (y + a)).comp_add_const y a
  have e : deriv (fun x ↦ A (x + a) + ρ * A (x + a) ^ 2 - ε * x) =
      fun x ↦ deriv A (x + a) + ρ * (2 * A (x + a) * deriv A (x + a)) - ε := by
    refine funext fun y ↦ ((((h0 y).add (((h0 y).pow 2).const_mul ρ)).sub
      ((hasDerivAt_id y).const_mul ε)).congr_deriv ?_).deriv
    simp
  rw [e]
  refine ((((h1 x).add ((((h0 x).const_mul 2).mul (h1 x)).const_mul ρ)).sub_const ε).congr_deriv
    ?_).deriv
  ring

/-- The square has slack `2 * deriv A a ^ 2` at `0`, where the function itself vanishes. For a small
coefficient `ρ` this gives slack on the whole half line. -/
theorem IsAiry.exists_slack {A : ℝ → ℝ} {a lam : ℝ} (h : IsAiry A a) (hlam : -a < lam) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x : ℝ, 0 ≤ x → 0 < (lam + a) * A (x + a) +
      ρ * (2 * deriv A (x + a) ^ 2 + (x + 2 * a + lam) * A (x + a) ^ 2) := by
  have hd : 0 < lam + a := by linarith
  obtain ⟨C, hC⟩ := h.bounded
  have hC0 : 0 < C := (h.pos (a + 1) (by linarith)).trans_le (hC _ (by linarith))
  set ρ := (lam + a) / (2 * (|2 * a + lam| + 1) * C)
  have hρ : 0 < ρ := by positivity
  have hρC : ρ * (|2 * a + lam| + 1) * C = (lam + a) / 2 := by
    simp only [ρ]
    field_simp
  refine ⟨ρ, hρ, fun x hx ↦ ?_⟩
  rcases hx.eq_or_lt with rfl | hx
  · have := h.deriv_zero_pos
    simp only [zero_add, h.zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero]
    positivity
  · have h1 : 0 < A (x + a) := h.pos _ (by linarith)
    have h2 : -(ρ * (2 * a + lam) * A (x + a)) ≤ (lam + a) / 2 := by
      rw [← hρC]
      calc -(ρ * (2 * a + lam) * A (x + a)) = ρ * -(2 * a + lam) * A (x + a) := by ring
        _ ≤ ρ * (|2 * a + lam| + 1) * C := by
          gcongr
          exacts [by linarith [neg_abs_le (2 * a + lam)], hC _ (by linarith)]
    have h3 := mul_le_mul_of_nonneg_right h2 h1.le
    have h4 : 0 ≤ ρ * (2 * deriv A (x + a) ^ 2 + x * A (x + a) ^ 2) := by positivity
    have h5 : 0 < (lam + a) / 2 * A (x + a) := by positivity
    linarith

/-- For `-a < lam` there is a strict subsolution, positive only on a bounded part of `x ≥ 0`. -/
theorem sub_of_airy {A : ℝ → ℝ} {a lam : ℝ} (h : IsAiry A a) (hlam : -a < lam) :
    ∃ g, Sub lam g := by
  have hl : 0 < lam := by linarith [h.neg]
  have hA : Continuous A := h.smooth.continuous
  have hA' : Continuous (deriv A) := h.smooth.continuous_deriv (by norm_num)
  obtain ⟨C, hC⟩ := h.bounded
  have hA1 : 0 < A (1 + a) := h.pos _ (by linarith)
  have hC0 : 0 < C := hA1.trans_le (hC _ (by linarith))
  obtain ⟨ρ, hρ, hP⟩ := h.exists_slack hlam
  have hc : Continuous fun x ↦ (lam + a) * A (x + a) +
      ρ * (2 * deriv A (x + a) ^ 2 + (x + 2 * a + lam) * A (x + a) ^ 2) := by fun_prop
  obtain ⟨m, hm, hmin⟩ : ∃ m, 0 < m ∧ ∀ x ∈ Set.Icc 0 (lam + 1), m ≤ (lam + a) * A (x + a) +
      ρ * (2 * deriv A (x + a) ^ 2 + (x + 2 * a + lam) * A (x + a) ^ 2) := by
    obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_Icc (a := 0) (b := lam + 1)).exists_isMinOn
      (Set.nonempty_Icc.mpr (by linarith)) hc.continuousOn
    exact ⟨_, hP x₀ hx₀.1, fun x hx ↦ hmin hx⟩
  -- the coefficient of the linear term
  obtain ⟨ε, hε, hε'⟩ := exists_between
    (lt_min hA1 (by positivity : 0 < m / (2 * (lam * (lam + 1)))))
  have hε1 : ε < A (1 + a) := hε'.trans_le (min_le_left _ _)
  have hε2 : ε * (lam * (lam + 1)) ≤ m / 2 := by
    have := (hε'.trans_le (min_le_right _ _)).le
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  refine ⟨fun x ↦ A (x + a) + ρ * A (x + a) ^ 2 - ε * x, ?_, by simp [h.zero],
    ⟨(C + ρ * C ^ 2) / ε + 2, by positivity, fun x hx ↦ ?_, 1, one_pos, ?_, ?_⟩,
    ⟨min (m / 2) (ε * (lam + 1)), by positivity, fun x hx _ ↦ ?_⟩⟩
  · have := h.smooth
    fun_prop
  · have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
    have h1 : C + ρ * C ^ 2 ≤ ε * x := by
      rw [← div_le_iff₀' hε]
      linarith
    have h2 : A (x + a) + ρ * A (x + a) ^ 2 ≤ C + ρ * C ^ 2 := by
      have := (h.pos (x + a) (by linarith)).le
      have := hC (x + a) (by linarith)
      gcongr
    linarith
  · have : 0 ≤ (C + ρ * C ^ 2) / ε := by positivity
    linarith
  · have : 0 ≤ ρ * A (1 + a) ^ 2 := by positivity
    linarith
  · rw [h.deriv_deriv_test]
    rcases le_total x (lam + 1) with hx1 | hx1
    · have h1 := hmin x ⟨hx, hx1⟩
      have h2 : -(lam * (lam + 1)) ≤ x * (x - lam) := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 hε.le
      linarith [min_le_left (m / 2) (ε * (lam + 1))]
    · have h1 : lam + 1 ≤ x * (x - lam) := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 hε.le
      linarith [min_le_right (m / 2) (ε * (lam + 1)), hP x hx]

end Stretched
