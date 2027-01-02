/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEntropyMap

@[expose] public section

/-!
# A common curvature correction
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem eulerSecond_scaled (N : ℕ) (γ c : ℝ) {x : ℝ} (hx : 0 < x) :
    x ^ 2 * eulerSecond N γ c x =
      eulerP N (γ * x) + (1 - γ) * x - eulerP N x - c * x ^ 2 := by
  simp only [eulerSecond, mul_sub, mul_add, eulerDD_scaled, one_mul]
  rw [show x ^ 2 * ((1 - γ) * x⁻¹) = (1 - γ) * x by
    rw [mul_left_comm, sq, mul_assoc, mul_inv_cancel₀ hx.ne', mul_one]]
  ring

theorem eulerSecond_nonneg (N : ℕ) {γ x R : ℝ}
    (hγ : 0 < γ) (hg : γ < 1) (hx : 0 < x) (hr : x ≤ R) :
    0 ≤ eulerSecond N γ (splitModulus γ R) x := by
  have hR := hx.trans_le hr
  have hm := splitModulus_pos hg hR
  have h : splitModulus γ R * x ^ 2 ≤ eulerMargin R * ((1 - γ) * x) := by
    calc
      _ ≤ splitModulus γ R * (R * x) :=
        mul_le_mul_of_nonneg_left (by rw [sq]; gcongr) hm.le
      _ = _ := by rw [← mul_assoc, splitModulus, div_mul_cancel₀ _ hR.ne', mul_assoc]
  apply nonneg_of_mul_nonneg_right _ (pow_pos hx 2)
  rw [eulerSecond_scaled N γ _ hx]
  exact sub_nonneg.mpr (h.trans (eulerP_gap N hγ hg hx hr))
end Thermal.Stability.Rate
