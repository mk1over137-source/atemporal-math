module

public import FccTaylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
P06. A necessary width bound. Three Taylor estimates on the finite
interval, together with the P03 tail bounds at its right endpoint,
give an explicit upper bound on the admissible width.
-/

public section

open Filter MeasureTheory Set

namespace Fcc

private theorem integral_triangle {a b K : ℝ} {f : ℝ → ℝ}
    (h : ∀ z ∈ uIcc a b, ‖f z‖ ≤ K * |z - a|) :
    ‖∫ z in a..b, f z‖ ≤ K * (b - a) ^ 2 / 2 := by
  rcases le_total a b with hab | hba
  · have hi : IntervalIntegrable (fun z : ℝ => z - a) volume a b :=
      (continuous_id.sub continuous_const).intervalIntegrable _ _
    refine (intervalIntegral.norm_integral_le_of_norm_le hab ?_ (hi.const_mul K)).trans ?_
    · refine Eventually.of_forall fun z hz => ?_
      have hb := h z (by rw [uIcc_of_le hab]; exact Ioc_subset_Icc_self hz)
      rwa [abs_of_nonneg (sub_nonneg.mpr hz.1.le)] at hb
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (f := fun z => z)
        (continuous_id.intervalIntegrable _ _) intervalIntegrable_const, integral_id,
        intervalIntegral.integral_const, smul_eq_mul]
      exact le_of_eq (by ring)
  · rw [intervalIntegral.integral_symm, norm_neg]
    have hi : IntervalIntegrable (fun z : ℝ => a - z) volume b a :=
      (continuous_const.sub continuous_id).intervalIntegrable _ _
    refine (intervalIntegral.norm_integral_le_of_norm_le hba ?_ (hi.const_mul K)).trans ?_
    · refine Eventually.of_forall fun z hz => ?_
      have hb := h z (by rw [uIcc_of_ge hba]; exact Ioc_subset_Icc_self hz)
      rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hz.2)] at hb
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (g := fun z => z)
        intervalIntegrable_const (continuous_id.intervalIntegrable _ _), integral_id,
        intervalIntegral.integral_const, smul_eq_mul]
      exact le_of_eq (by ring)

/-- Sharp factor 1/2 in the Taylor estimate, assuming only absolute continuity
of the function and derivative and an almost everywhere curvature bound. -/
theorem absTaylorHalf {V : ℝ → ℝ} {a b K : ℝ}
    (hc : AbsolutelyContinuousOnInterval V a b)
    (hac : AbsolutelyContinuousOnInterval (deriv V) a b)
    (hd : ∀ᵐ z ∂volume.restrict (uIcc a b), |deriv (deriv V) z| ≤ K) :
    |V b - V a - deriv V a * (b - a)| ≤ K * (b - a) ^ 2 / 2 := by
  have h := integral_triangle (a := a) (b := b) (K := K)
    (f := fun z => deriv V z - deriv V a) (by
      intro z hz
      rw [Real.norm_eq_abs]
      have hu := uIcc_subset_uIcc_left hz
      exact slope_increment (hac.mono hu) (ae_restrict_of_ae_restrict_of_subset hu hd))
  rw [intervalIntegral.integral_sub hc.intervalIntegrable_deriv intervalIntegrable_const,
    hc.integral_deriv_eq_sub, intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a),
    Real.norm_eq_abs] at h
  exact h

private theorem half_interval {l r K : ℝ} {V : ℝ → ℝ}
    (hc : AbsolutelyContinuousOnInterval V l r)
    (hac : AbsolutelyContinuousOnInterval (deriv V) l r)
    (hd : ∀ᵐ z ∂volume.restrict (Icc l r), |deriv (deriv V) z| ≤ K)
    ⦃a b : ℝ⦄ (ha : a ∈ Icc l r) (hb : b ∈ Icc l r) :
    |V b - V a - deriv V a * (b - a)| ≤ K * (b - a) ^ 2 / 2 := by
  have hs : uIcc a b ⊆ Icc l r :=
    Icc_subset_Icc (le_min ha.1 hb.1) (max_le ha.2 hb.2)
  have hu : uIcc a b ⊆ uIcc l r := hs.trans Icc_subset_uIcc
  exact absTaylorHalf (hc.mono hu) (hac.mono hu)
    (ae_restrict_of_ae_restrict_of_subset hs hd)

private theorem gap_compare {s t m q K : ℝ} {V : ℝ → ℝ}
    (hm : m = (3 * t - s) / 2) (hmq : m ≤ q)
    (hs : V s - V t - deriv V t * (s - t) ≤ K * (s - t) ^ 2 / 2)
    (ht : V m - V t - deriv V t * (m - t) ≤ K * (m - t) ^ 2 / 2)
    (hq : -(K * (m - q) ^ 2 / 2) ≤ V m - V q - deriv V q * (m - q)) :
    V s - 3 * V t ≤ (3 / 4 * (t - s) ^ 2 + (q - m) ^ 2) * K +
      (2 * |V q| + 2 * (q - m) * |deriv V q|) := by
  have hd := mul_le_mul_of_nonneg_left (le_abs_self (deriv V q)) (sub_nonneg.mpr hmq)
  subst m
  linarith only [hs, ht, hq, hd, neg_le_abs (V q)]

private theorem gap_geometry {s t q m : ℝ}
    (hs : 1.63299 ≤ s ∧ s ≤ 1.63300)
    (ht : 1.73205 ≤ t ∧ t ≤ 1.73206)
    (hq : 1.87082 ≤ q ∧ q ≤ 1.87083)
    (hm : m = (3 * t - s) / 2) :
    s ≤ t ∧ t ≤ m ∧ m ≤ q ∧ q - m ≤ 0.09 ∧
      3 / 4 * (t - s) ^ 2 + (q - m) ^ 2 ≤ 0.01533 := by
  have hd : 0 ≤ t - s := by linarith
  have he : 0 ≤ q - m := by linarith
  have hdt := pow_le_pow_left₀ hd (show t - s ≤ 0.09907 by linarith) 2
  have het := pow_le_pow_left₀ he (show q - m ≤ 0.089255 by linarith) 2
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private theorem gap_tail {α d q : ℝ} {V : ℝ → ℝ}
    (hd : d ≤ 0.09) (hq : 1.87 ≤ q)
    (hD : |deriv V q| ≤ α * (q ^ 9)⁻¹ / 9) (hV : |V q| ≤ α * (q ^ 8)⁻¹ / 72) :
    2 * |V q| + 2 * d * |deriv V q| ≤ 0.0003 * α := by
  have hα : 0 ≤ α := by
    have h := (abs_nonneg _).trans hV
    have hp : 0 < q := by linarith
    rw [mul_div_assoc] at h
    exact nonneg_of_mul_nonneg_left h (by positivity)
  have h₈ : (149 : ℝ) ≤ q ^ 8 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hq 8)
  have h₉ : (278 : ℝ) ≤ q ^ 9 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hq 9)
  have h₁ := mul_le_mul_of_nonneg_left
    (inv_anti₀ (by norm_num : (0 : ℝ) < 149) h₈) hα
  have h₂ := mul_le_mul_of_nonneg_left
    (inv_anti₀ (by norm_num : (0 : ℝ) < 278) h₉) hα
  have h₃ := mul_le_mul_of_nonneg_right hd (abs_nonneg (deriv V q))
  linarith only [hα, h₁, h₂, h₃, hD, hV]

/-- Upper bound for the two-shell gap, with exact rational coefficients. -/
theorem gapUpper {κ α : ℝ} {V : ℝ → ℝ}
    (hα : 0 < α) (ha : α < 1 / 10) (hv : admissible κ α V) :
    V (Real.sqrt (8 / 3)) - 3 * V (Real.sqrt 3) ≤
      0.01533 * α ^ ((1 : ℝ) / 4) + 0.0003 * α := by
  let s := Real.sqrt (8 / 3)
  let t := Real.sqrt 3
  let q := Real.sqrt (7 / 2)
  let m := (3 * t - s) / 2
  have hs : 1.63299 ≤ s ∧ s ≤ 1.63300 := by
    unfold s
    rw [Real.le_sqrt (by norm_num) (by norm_num), Real.sqrt_le_iff]
    norm_num
  have ht : 1.73205 ≤ t ∧ t ≤ 1.73206 := by
    unfold t
    rw [Real.le_sqrt (by norm_num) (by norm_num), Real.sqrt_le_iff]
    norm_num
  have hq : 1.87082 ≤ q ∧ q ≤ 1.87083 := by
    unfold q
    rw [Real.le_sqrt (by norm_num) (by norm_num), Real.sqrt_le_iff]
    norm_num
  obtain ⟨hst, htm, hmq, he, hk⟩ := gap_geometry hs ht hq (m := m) rfl
  have hls : 1 + α ≤ s := by linarith
  have hlt := hls.trans hst
  have hlm := hlt.trans htm
  have hlq := hlm.trans hmq
  have hc : AbsolutelyContinuousOnInterval V (1 + α) q := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    rw [uIcc_of_le hlq]
    exact hv.1.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (by linarith)))
  have hT := half_interval hc (hv.2.1 _ hlq) hv.2.2.2.2.2.2.1
  have h₁ : s ∈ Icc (1 + α) q := ⟨hls, hst.trans (htm.trans hmq)⟩
  have h₂ : t ∈ Icc (1 + α) q := ⟨hlt, htm.trans hmq⟩
  have h₃ : m ∈ Icc (1 + α) q := ⟨hlm, hmq⟩
  have h₄ : q ∈ Icc (1 + α) q := ⟨hlq, le_rfl⟩
  have hb := gap_compare (s := s) (t := t) (V := V) rfl hmq
    (abs_le.mp (hT h₂ h₁)).2 (abs_le.mp (hT h₂ h₃)).2 (abs_le.mp (hT h₄ h₃)).1
  obtain ⟨hd, hV⟩ := (tailUniform κ α hα ha V hv).2.1 q le_rfl
  exact hb.trans (add_le_add (mul_le_mul_of_nonneg_right hk (by positivity))
    (gap_tail he (by linarith : 1.87 ≤ q) hd hV))

/-- The required gap is too large for any potential at or above this width. -/
theorem necessaryWidth {κ α : ℝ} {V : ℝ → ℝ}
    (hα : 0 < α) (ha : α < 1 / 10) (hv : admissible κ α V) :
    α < 56 / 1000000000 := by
  let A := α ^ ((1 : ℝ) / 4)
  have hp : 0 < A := by unfold A; positivity
  have hs : A ^ 2 = Real.sqrt α := by
    unfold A
    rw [← Real.rpow_mul_natCast hα.le, Real.sqrt_eq_rpow]
    norm_num
  have h₁ : α ≤ Real.sqrt α := (Real.le_sqrt hα.le hα.le).mpr (by nlinarith)
  have h₂ := hv.2.2.2.2.2.2.2.2.1.trans (gapUpper hα ha hv)
  have h₃ : A ≤ 0.01534 := by
    by_contra! hn
    have hm := mul_lt_mul_of_pos_right hn hp
    change Real.sqrt α ≤ 0.01533 * A + 0.0003 * α at h₂
    nlinarith only [h₁, h₂, hs, hp, hm]
  have hf : A ^ 4 = α := by
    rw [show 4 = 2 * 2 by norm_num, pow_mul, hs, Real.sq_sqrt hα.le]
  exact hf ▸ lt_of_le_of_lt (pow_le_pow_left₀ hp.le h₃ 4) (by norm_num)

end Fcc
