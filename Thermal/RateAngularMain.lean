/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateAngularBound

@[expose] public section

/-!
# Balancing any ordered pair of interior poles
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem viaShifts.axis {z : ℂ} (hz : ‖z‖ < 1) : viaShifts z 0 ‖z‖ 0 := by
  by_cases he : z = 0
  · subst z
    rw [norm_zero, Complex.ofReal_zero]
    exact Relation.ReflTransGen.refl
  have hq : ‖(‖z‖ : ℂ) / z‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr he)]
  have h := viaShifts.rotate hz (show ‖(0 : ℂ)‖ < 1 by simp) hq
  rwa [mul_zero, div_mul_cancel₀ _ he] at h

theorem viaShifts.balance {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ viaShifts a b (-south d) (south d) := by
  have h := viaShifts.step a b hb
  rw [pole_self] at h
  have ht := pole_inside hb ha
  obtain ⟨r, hr, hu, he⟩ := radial_balance (norm_nonneg _) ht
  have hr' : ‖(r : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hr]; exact hu
  have k := (h.trans (viaShifts.axis ht)).trans (viaShifts.step _ _ hr')
  rw [he, show pole (r : ℂ) 0 = -r by simp [pole]] at k
  refine ⟨1 - r, sub_pos.mpr hu, sub_le_self _ hr, ?_⟩
  simpa only [south, sub_sub_cancel, neg_neg] using k
end Thermal.Stability.Rate
