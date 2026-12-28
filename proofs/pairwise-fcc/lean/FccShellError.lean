module

public import FccShellWindow
public import FccStress

/-! P30, P33. Uniform weights at noncontact radii. -/

public section

namespace Fcc

private theorem slope_rescale {r A d K : ℝ} (hr : 0 < r) (hA : 0 ≤ A) (hK : 0 < K)
    (hm : r < 2 → d ≤ K * A)
    (ht : 2 ≤ r → d ≤ A * (r ^ 9)⁻¹ / 9) :
    d ≤ (512 * K + 1) * A * (r ^ 9)⁻¹ := by
  rcases lt_or_ge r 2 with h | h
  · rw [le_mul_inv_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right (hm h) (by positivity : 0 ≤ r ^ 9)).trans ?_
    have hp := pow_le_pow_left₀ hr.le h.le 9
    nlinarith only [mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ K * A), hA]
  · refine (ht h).trans ?_
    have hx : 0 ≤ A * (r ^ 9)⁻¹ := by positivity
    rw [mul_assoc]
    nlinarith only [hx, mul_nonneg hK.le hx]

/-- All nonunit shell derivatives are controlled by one ninth inverse power. -/
theorem shellSlope :
    ∃ K : ℝ, 0 < K ∧ ∀ κ α : ℝ, 0 < α → α < 1 / 10 → ∀ V : ℝ → ℝ, admissible κ α V →
      ∀ v ∈ lattice, 1 < ‖v‖ →
        |deriv V ‖v‖| ≤ K * α ^ ((1 : ℝ) / 4) * (‖v‖ ^ 9)⁻¹ := by
  refine ⟨512 * 12 + 1, by positivity, ?_⟩
  intro κ α hα ha V hv v hl hr
  have hk : (0 : ℝ) < 12 := by norm_num
  obtain ⟨-, hf, hm, -⟩ := tailUniform κ α hα ha V hv
  have hw := shell_window (norm_sq_nat v hl) hr ha
    (show |‖v‖ - ‖v‖| ≤ ‖v‖ / 40 by rw [sub_self, abs_zero]; positivity)
  refine slope_rescale (zero_lt_one.trans hr) (by positivity) hk ?_ ?_
  · intro h
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hm _ ⟨hw.1, hw.2.1 h⟩)
  · intro h
    have hA : α ≤ α ^ ((1 : ℝ) / 4) :=
      Real.self_le_rpow_of_le_one hα.le (by linarith) (by norm_num)
    exact (hf _ (hw.2.2 h).1).1.trans (by gcongr)

private theorem linearCost {a p d l r A Q K C : ℝ} (hr : 0 < r)
    (hA : 0 ≤ A) (hK : 0 ≤ K)
    (ht : |a - p * d| ≤ 1024 * A * (r ^ 10)⁻¹ * d ^ 2)
    (hp : |p| ≤ K * A * (r ^ 9)⁻¹)
    (hl : |d - l| ≤ C * Q) (hd : d ^ 2 ≤ C * r * Q) :
    |a - p * l| ≤ ((1024 + K) * C) * A * (r ^ 9)⁻¹ * Q := by
  calc
    |a - p * l| = |a - p * d + p * (d - l)| := by ring_nf
    _ ≤ |a - p * d| + |p * (d - l)| := abs_add_le _ _
    _ ≤ 1024 * A * (r ^ 10)⁻¹ * (C * r * Q) + K * A * (r ^ 9)⁻¹ * (C * Q) := by
      rw [abs_mul]
      exact add_le_add (ht.trans (mul_le_mul_of_nonneg_left hd (by positivity)))
        (mul_le_mul hp hl (abs_nonneg _) (by positivity))
    _ = _ := by field_simp

/-- Pointwise potential error for a bond satisfying the two P29 bounds. -/
theorem shellError {κ α K C Q l s : ℝ} {V : ℝ → ℝ} {v : Point} (hV : admissible κ α V)
    (hα : 0 < α) (ha : α < 1 / 10) (hv : v ∈ lattice) (hr : 1 < ‖v‖)
    (hK : 0 < K) (hp : |deriv V ‖v‖| ≤ K * α ^ ((1 : ℝ) / 4) * (‖v‖ ^ 9)⁻¹)
    (hs : |s - ‖v‖| ≤ ‖v‖ / 40)
    (hl : |s - ‖v‖ - l| ≤ C * Q) (hd : (s - ‖v‖) ^ 2 ≤ C * ‖v‖ * Q) :
    |V s - V ‖v‖ - deriv V ‖v‖ * l| ≤
      ((1024 + K) * C) * α ^ ((1 : ℝ) / 4) * (‖v‖ ^ 9)⁻¹ * Q :=
  linearCost (zero_lt_one.trans hr) (by positivity) hK.le
    (shell_taylor hV hα ha (norm_sq_nat v hv) hr hs) hp hl hd

end Fcc
