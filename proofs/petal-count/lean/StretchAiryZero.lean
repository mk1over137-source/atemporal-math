/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this part of the Lean proof for the petal count manuscript.
-/
import StretchAiryODE

/-!
# The largest zero of the Airy function

Partial sums of the entire solutions at `5` enclose `airyRatio` between `0.7290105` and `0.7290117`.
With partial sums at `-2.33811` and `-2.3381` this shows that `airyDecay` is negative at the first
point and positive at the second. It is also positive to the right of the second point, so its
largest zero lies between the two. The main results are `exists_airy`, `airy_unique`,
`airy_proportional` and `airy_zero_bounds`. All numbers are rational, and all bounds come from the
tail estimate `hyp_tail`.
-/

namespace Stretched

/-! ## An enclosure of the ratio -/

theorem airyRatio_pos : 0 < airyRatio := by simpa [airyOne'] using lt_airyRatio le_rfl

theorem airyRatio_lt_rat : airyRatio < 0.7290117 := by
  have h1 : hyp (2 / 3) (5 ^ 3 / 9) ≤ 534.8543 :=
    hyp_le (by norm_num) 15 (by norm_num [abs_of_pos])
      (by norm_num [Finset.sum_range_succ, hypCoeff, abs_of_pos])
  have h2 : 146.734085 ≤ hyp (4 / 3) (5 ^ 3 / 9) :=
    le_hyp (by norm_num) 15 (by norm_num [abs_of_pos])
      (by norm_num [Finset.sum_range_succ, hypCoeff, abs_of_pos])
  refine (airyRatio_lt (x := 5) (by norm_num)).trans_le ?_
  rw [div_le_iff₀ (airyTwo_pos (by norm_num)), airyOne, airyTwo]
  linarith

theorem rat_lt_airyRatio : 0.7290105 < airyRatio := by
  have h1 : hyp (1 / 3) (5 ^ 3 / 9) ≤ 1601.4467 :=
    hyp_le (by norm_num) 15 (by norm_num [abs_of_pos])
      (by norm_num [Finset.sum_range_succ, hypCoeff, abs_of_pos])
  have h2 : 93.397718 ≤ hyp (5 / 3) (5 ^ 3 / 9) :=
    le_hyp (by norm_num) 15 (by norm_num [abs_of_pos])
      (by norm_num [Finset.sum_range_succ, hypCoeff, abs_of_pos])
  refine lt_of_le_of_lt ?_ (lt_airyRatio (x := 5) (by norm_num))
  rw [le_div_iff₀ (airyTwo'_pos (by norm_num)), airyOne', airyTwo']
  linarith

/-! ## The signs of the decaying solution on the negative axis -/

theorem airyDecay_neg_arg (t : ℝ) : airyDecay (-t) =
    hyp (2 / 3) (-(t ^ 3 / 9)) + airyRatio * (t * hyp (4 / 3) (-(t ^ 3 / 9))) := by
  rw [airyDecay, airyOne, airyTwo, show (-t) ^ 3 / 9 = -(t ^ 3 / 9) by ring]
  ring

theorem airyDecay'_neg_arg (t : ℝ) : airyDecay' (-t) =
    t ^ 2 / 2 * hyp (5 / 3) (-(t ^ 3 / 9)) + airyRatio * -hyp (1 / 3) (-(t ^ 3 / 9)) := by
  rw [airyDecay', airyOne', airyTwo', show (-t) ^ 3 / 9 = -(t ^ 3 / 9) by ring]
  ring

theorem airyDecay_neg_left : airyDecay (-2.33811) < 0 := by
  have h1 : hyp (2 / 3) (-(2.33811 ^ 3 / 9)) ≤ -0.36910598 :=
    hyp_le (by norm_num) 8 (by norm_num [abs_of_neg])
      (by norm_num [Finset.sum_range_succ, hypCoeff, abs_of_neg])
  have h2 : hyp (4 / 3) (-(2.33811 ^ 3 / 9)) ≤ 0.21654393 :=
    hyp_le (by norm_num) 8 (by norm_num [abs_of_neg])
      (by norm_num [Finset.sum_range_succ, hypCoeff, abs_of_neg])
  rw [airyDecay_neg_arg]
  calc _ ≤ -0.36910598 + airyRatio * (2.33811 * 0.21654393) := by
        have := airyRatio_pos
        gcongr
    _ < 0 := by linarith [airyRatio_lt_rat]

theorem airyDecay_pos_right : 0 < airyDecay (-2.3381) := by
  have h1 : -0.3690966 ≤ hyp (2 / 3) (-(2.3381 ^ 3 / 9)) :=
    le_hyp (by norm_num) 8 (by norm_num [abs_of_neg])
      (by norm_num [Finset.sum_range_succ, hypCoeff, abs_of_neg])
  have h2 : 0.21655084 ≤ hyp (4 / 3) (-(2.3381 ^ 3 / 9)) :=
    le_hyp (by norm_num) 8 (by norm_num [abs_of_neg])
      (by norm_num [Finset.sum_range_succ, hypCoeff, abs_of_neg])
  rw [airyDecay_neg_arg]
  calc 0 < -0.3690966 + airyRatio * (2.3381 * 0.21655084) := by linarith [rat_lt_airyRatio]
    _ ≤ _ := by
        have := airyRatio_pos
        gcongr

/-- For `t ^ 3 / 9 ≤ 3 / 4` both terms of `airyDecay (-t)` are positive. -/
theorem airyDecay_pos_of_small {t : ℝ} (ht : 0 ≤ t) (h : t ^ 3 / 9 ≤ 3 / 4) :
    0 < airyDecay (-t) := by
  have hw : 0 ≤ t ^ 3 / 9 := by positivity
  rw [airyDecay_neg_arg]
  generalize t ^ 3 / 9 = w at h hw
  have h1 : 0 < hyp (2 / 3) (-w) := by
    refine lt_of_lt_of_le ?_ (le_hyp (by norm_num) 3 ?_ le_rfl)
    all_goals norm_num [Finset.sum_range_succ, hypCoeff, abs_of_nonneg hw]
    · nlinarith [mul_nonneg hw hw, mul_nonneg hw (sub_nonneg.mpr h)]
    · linarith
  have h2 : 0 < hyp (4 / 3) (-w) := by
    refine lt_of_lt_of_le ?_ (le_hyp (by norm_num) 2 ?_ le_rfl)
    all_goals norm_num [Finset.sum_range_succ, hypCoeff, abs_of_nonneg hw]
    · nlinarith
    · linarith
  have := airyRatio_pos
  positivity

/-- For `3 / 4 ≤ t ^ 3 / 9 ≤ 1.421` both terms of `airyDecay' (-t)` are positive. -/
theorem airyDecay'_pos_of_large {t : ℝ} (h : 3 / 4 ≤ t ^ 3 / 9) (h' : t ^ 3 / 9 ≤ 1.421) :
    0 < airyDecay' (-t) := by
  rw [airyDecay'_neg_arg]
  generalize t ^ 3 / 9 = w at h h'
  norm_num at h'
  have hw : 0 ≤ w := by linarith
  have h1 : 0 < hyp (5 / 3) (-w) := by
    refine lt_of_lt_of_le ?_ (le_hyp (by norm_num) 3 ?_ le_rfl)
    all_goals norm_num [Finset.sum_range_succ, hypCoeff, abs_of_nonneg hw]
    · nlinarith [mul_nonneg hw hw, mul_nonneg hw (sub_nonneg.mpr h')]
    · linarith
  have h2 : 0 < -hyp (1 / 3) (-w) := by
    refine neg_pos.mpr (lt_of_le_of_lt (hyp_le (by norm_num) 3 ?_ le_rfl) ?_)
    all_goals norm_num [Finset.sum_range_succ, hypCoeff, abs_of_nonneg hw]
    · linarith
    · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h'), mul_nonneg hw hw,
        mul_nonneg hw (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h'))]
  have := airyRatio_pos
  positivity

/-- The decaying solution has no zero on `[-2.3381, ∞)`. -/
theorem airyDecay_pos {x : ℝ} (hx : -2.3381 ≤ x) : 0 < airyDecay x := by
  rcases le_total 0 x with h0 | h0
  · exact airyDecay_pos_of_nonneg h0
  rcases le_total ((-x) ^ 3 / 9) (3 / 4) with h | h
  · simpa using airyDecay_pos_of_small (neg_nonneg.mpr h0) h
  have hm : StrictMonoOn airyDecay (Set.Icc (-2.3381) x) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun y _ ↦ (airyDecay_hasDerivAt y).continuousAt.continuousWithinAt) fun y hy ↦ ?_
    rw [interior_Icc] at hy
    rw [(airyDecay_hasDerivAt y).deriv, ← neg_neg y]
    refine airyDecay'_pos_of_large (h.trans ?_) ?_
    · have := hy.2.le
      gcongr
      linarith
    · have : (-y) ^ 3 ≤ 2.3381 ^ 3 := by
        gcongr
        · linarith [hy.2]
        · linarith [hy.1]
      norm_num at this ⊢
      linarith
  exact airyDecay_pos_right.trans_le
    (hm.monotoneOn (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx)

/-! ## Existence -/

theorem airyDecay_continuous : Continuous airyDecay :=
  continuous_iff_continuousAt.mpr fun x ↦ (airyDecay_hasDerivAt x).continuousAt

theorem deriv_airyDecay : deriv airyDecay = airyDecay' :=
  funext fun x ↦ (airyDecay_hasDerivAt x).deriv

theorem deriv_airyDecay' : deriv airyDecay' = fun x ↦ x * airyDecay x :=
  funext fun x ↦ (airyDecay'_hasDerivAt x).deriv

theorem airyDecay_contDiff : ContDiff ℝ 3 airyDecay := by
  have h0 : Differentiable ℝ airyDecay := fun x ↦ (airyDecay_hasDerivAt x).differentiableAt
  have h0' : Differentiable ℝ airyDecay' := fun x ↦ (airyDecay'_hasDerivAt x).differentiableAt
  have h1 : ContDiff ℝ 1 airyDecay := by
    rw [contDiff_one_iff_deriv, deriv_airyDecay]
    exact ⟨h0, h0'.continuous⟩
  have h2 : ContDiff ℝ 2 airyDecay' := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv, deriv_airyDecay']
    exact ⟨h0', by simp, contDiff_id.mul h1⟩
  rw [show (3 : WithTop ℕ∞) = 2 + 1 by norm_num, contDiff_succ_iff_deriv, deriv_airyDecay]
  exact ⟨h0, by simp, h2⟩

/-- The decaying solution has a largest zero, and it satisfies the conditions of `IsAiry` there. -/
theorem exists_isAiry_airyDecay : ∃ a, IsAiry airyDecay a := by
  have hcont := airyDecay_continuous
  have hK : IsCompact (Set.Icc (-2.33811 : ℝ) 0 ∩ airyDecay ⁻¹' {0}) :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage hcont)
  have hne : (Set.Icc (-2.33811 : ℝ) 0 ∩ airyDecay ⁻¹' {0}).Nonempty := by
    obtain ⟨x, hx, h⟩ := intermediate_value_Icc (by norm_num : (-2.33811 : ℝ) ≤ 0)
      hcont.continuousOn ⟨airyDecay_neg_left.le, airyDecay_zero ▸ zero_le_one⟩
    exact ⟨x, hx, h⟩
  obtain ⟨a, ⟨ha, h0⟩, hmax⟩ := hK.exists_isGreatest hne
  refine ⟨a, airyDecay_contDiff, fun x ↦ ?_, h0, fun x hx ↦ ?_, ?_⟩
  · rw [deriv_airyDecay, deriv_airyDecay']
  · by_contra! h
    have hx0 : x ≤ 0 := by
      by_contra! hx0
      exact h.not_gt (airyDecay_pos_of_nonneg hx0.le)
    obtain ⟨y, hy, h1⟩ := intermediate_value_Icc hx0 hcont.continuousOn
      ⟨h, airyDecay_zero ▸ zero_le_one⟩
    exact (hx.trans_le hy.1).not_ge (hmax ⟨⟨ha.1.trans (hx.le.trans hy.1), hy.2⟩, h1⟩)
  · obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := 0)).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨max C 1, fun x hx ↦ ?_⟩
    rcases le_total x 0 with h | h
    · exact ((le_abs_self _).trans (hC x ⟨hx, h⟩)).trans (le_max_left _ _)
    · refine ((airyDecay_le h).trans ?_).trans (le_max_right _ _)
      exact div_le_one_of_le₀ (airyTwo'_ge_one h) (airyTwo'_pos h).le

/-- There is a solution of Airy's equation that vanishes at some `a < 0` and is positive and bounded
to the right of `a`. -/
theorem exists_airy : ∃ (A : ℝ → ℝ) (a : ℝ), IsAiry A a ∧ a < 0 := by
  obtain ⟨a, h⟩ := exists_isAiry_airyDecay
  refine ⟨airyDecay, a, h, ?_⟩
  by_contra! ha
  exact (airyDecay_pos_of_nonneg ha).ne' h.zero

/-! ## Uniqueness and the enclosure of the zero -/

/-- The point `a` of `IsAiry A a` is the largest zero of `airyDecay`. -/
theorem IsAiry.isGreatest {A : ℝ → ℝ} {a : ℝ} (h : IsAiry A a) :
    IsGreatest {x | airyDecay x = 0} a := by
  refine ⟨?_, fun x (hx : airyDecay x = 0) ↦ ?_⟩
  · simpa [h.eq_airyDecay a, h.pos_zero.ne'] using h.zero
  · by_contra! hax
    simpa [h.eq_airyDecay x, hx] using h.pos x hax

/-- The point `a` of `IsAiry A a` is the largest zero of `A` itself. -/
theorem IsAiry.isGreatest_self {A : ℝ → ℝ} {a : ℝ} (h : IsAiry A a) : IsGreatest {x | A x = 0} a :=
  ⟨h.zero, fun x hx => not_lt.mp fun hl => (h.pos x hl).ne' hx⟩

/-- `IsAiry` characterises one function up to a positive factor: `IsAiry A a` holds exactly when
`A` is a positive multiple of `airyDecay` and `a` is the largest zero of `airyDecay`. -/
theorem isAiry_iff (A : ℝ → ℝ) (a : ℝ) :
    IsAiry A a ↔ (∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, A x = c * airyDecay x) ∧
      IsGreatest {x : ℝ | airyDecay x = 0} a := by
  constructor
  · intro h
    exact ⟨⟨A 0, h.pos_zero, h.eq_airyDecay⟩, h.isGreatest⟩
  · rintro ⟨⟨c, hc, hA⟩, hg⟩
    obtain ⟨b, hb⟩ := exists_isAiry_airyDecay
    obtain rfl : a = b := hg.unique hb.isGreatest
    have e : A = fun x => c * airyDecay x := funext hA
    have d1 : deriv A = fun x => c * deriv airyDecay x := by
      rw [e]; funext x; exact deriv_const_mul c (hb.hasDerivAt x).differentiableAt
    refine ⟨by rw [e]; exact contDiff_const.mul hb.smooth, fun x => ?_, by rw [hA, hb.zero, mul_zero],
      fun x hx => by rw [hA]; exact mul_pos hc (hb.pos x hx), ?_⟩
    · rw [d1, deriv_const_mul c (hb.hasDerivAt_deriv x).differentiableAt, hb.equation x, hA]; ring
    · obtain ⟨C, hC⟩ := hb.bounded
      exact ⟨c * C, fun x hx => by rw [hA]; exact mul_le_mul_of_nonneg_left (hC x hx) hc.le⟩

/-- The zero in `IsAiry` does not depend on the solution. -/
theorem airy_unique {A B : ℝ → ℝ} {a b : ℝ} (hA : IsAiry A a) (hB : IsAiry B b) : a = b :=
  hA.isGreatest.unique hB.isGreatest

/-- Two solutions as in `IsAiry` differ by a positive factor. -/
theorem airy_proportional {A B : ℝ → ℝ} {a b : ℝ} (hA : IsAiry A a) (hB : IsAiry B b) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, B x = c * A x := by
  refine ⟨B 0 / A 0, div_pos hB.pos_zero hA.pos_zero, fun x ↦ ?_⟩
  have := hA.pos_zero.ne'
  rw [hA.eq_airyDecay x, hB.eq_airyDecay x]
  field_simp

/-- A rational enclosure of the largest zero of the Airy function. -/
theorem airy_zero_bounds {A : ℝ → ℝ} {a : ℝ} (h : IsAiry A a) : -2.33811 < a ∧ a < -2.3381 := by
  constructor
  · by_contra! ha
    have h1 : 0 ≤ A (-2.33811) := by
      rcases ha.eq_or_lt with rfl | ha
      exacts [h.zero.ge, (h.pos _ ha).le]
    rw [h.eq_airyDecay] at h1
    exact airyDecay_neg_left.not_ge (nonneg_of_mul_nonneg_right h1 h.pos_zero)
  · by_contra! ha
    exact (airyDecay_pos ha).ne' h.isGreatest.1

theorem IsAiry.neg {A : ℝ → ℝ} {a : ℝ} (h : IsAiry A a) : a < 0 :=
  (airy_zero_bounds h).2.trans (by norm_num)

end Stretched
