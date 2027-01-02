/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateAngularScalar

@[expose] public section

/-!
# Rotate a pair using common shifts alone
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {a b q : ℂ}

theorem viaShifts.rotate_ne (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (hq : ‖q‖ = 1) (hn : q ≠ -1) : viaShifts a b (q * a) (q * b) := by
  obtain ⟨u, v, hu, hv, he⟩ := phase_parameters hq hn
  have h := viaShifts.phase ha hb hu hv
  rwa [← he]

theorem viaShifts.rotate (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (hq : ‖q‖ = 1) : viaShifts a b (q * a) (q * b) := by
  by_cases hn : q = -1
  · have hi : Complex.I ≠ -1 := by
      intro h
      have he := congrArg Complex.im h
      norm_num at he
    have h₁ : ‖Complex.I * a‖ < 1 := by simpa [norm_mul] using ha
    have h₂ : ‖Complex.I * b‖ < 1 := by simpa [norm_mul] using hb
    have h := (viaShifts.rotate_ne ha hb Complex.norm_I hi).trans
      (viaShifts.rotate_ne h₁ h₂ Complex.norm_I hi)
    rw [← mul_assoc, ← mul_assoc, Complex.I_mul_I] at h
    rwa [hn]
  exact viaShifts.rotate_ne ha hb hq hn
end Thermal.Stability.Rate
