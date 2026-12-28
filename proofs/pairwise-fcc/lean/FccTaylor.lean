module

public import FccTail
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! P30. Estimate the remainder using absolute continuity, in either orientation. -/

public section

open Set MeasureTheory Filter

namespace Fcc

/-- On an interval in either orientation an a.e. derivative bound controls increments. -/
theorem slope_increment {f : ℝ → ℝ} {a b K : ℝ}
    (hac : AbsolutelyContinuousOnInterval f a b)
    (hd : ∀ᵐ z ∂volume.restrict (uIcc a b), |deriv f z| ≤ K) :
    |f b - f a| ≤ K * |b - a| := by
  rw [← hac.integral_deriv_eq_sub, ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
  simp only [Real.norm_eq_abs, ← ae_restrict_iff' measurableSet_uIoc]
  exact ae_restrict_of_ae_restrict_of_subset uIoc_subset_uIcc hd

/-- The absolute Taylor cost with an unimportant factor of two in the constant.
No classical second derivative is assumed at an exceptional point. -/
theorem absTaylor {V : ℝ → ℝ} {a b K : ℝ} (hK : 0 ≤ K)
    (hc : AbsolutelyContinuousOnInterval V a b)
    (hac : AbsolutelyContinuousOnInterval (deriv V) a b)
    (hd : ∀ᵐ z ∂volume.restrict (uIcc a b), |deriv (deriv V) z| ≤ K) :
    |V b - V a - deriv V a * (b - a)| ≤ K * (b - a) ^ 2 := by
  have hm : ∀ᵐ x, x ∈ uIoc a b → ‖deriv V x - deriv V a‖ ≤ K * |b - a| := by
    refine Eventually.of_forall fun x hx => ?_
    have hu := uIcc_subset_uIcc_left (uIoc_subset_uIcc hx)
    have ht := slope_increment (hac.mono hu) (ae_restrict_of_ae_restrict_of_subset hu hd)
    rw [Real.norm_eq_abs]
    refine ht.trans (mul_le_mul_of_nonneg_left ?_ hK)
    rcases mem_uIcc.mp (uIoc_subset_uIcc hx) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h.1)]
      exact (sub_le_sub_right h.2 a).trans (le_abs_self _)
    · rw [abs_of_nonpos (sub_nonpos.mpr h.2)]
      linarith [neg_le_abs (b - a), h.1]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const_ae hm
  rw [intervalIntegral.integral_sub hc.intervalIntegrable_deriv intervalIntegrable_const,
    hc.integral_deriv_eq_sub, intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a),
    Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] at h
  exact h

/-- Apply the previous estimate on any interval of radii beyond the well. -/
theorem admissibleTaylor {κ α a b K : ℝ} {V : ℝ → ℝ} (hV : admissible κ α V)
    (ha : 0 ≤ α) (h₁ : 1 + α ≤ a) (h₂ : 1 + α ≤ b) (hK : 0 ≤ K)
    (hd : ∀ᵐ z ∂volume.restrict (uIcc a b), |deriv (deriv V) z| ≤ K) :
    |V b - V a - deriv V a * (b - a)| ≤ K * (b - a) ^ 2 := by
  have h : 1 + α ≤ min a b := le_min h₁ h₂
  refine absTaylor hK (ContDiffOn.absolutelyContinuousOnInterval
    (hV.1.mono (fun _ hx => le_trans (by linarith : 0 ≤ min a b) hx.1))) ?_ hd
  have he := h₁.trans (le_max_left a b)
  apply (hV.2.1 _ he).mono
  rw [uIcc_of_le he]
  exact Icc_subset_Icc h le_rfl

end Fcc
