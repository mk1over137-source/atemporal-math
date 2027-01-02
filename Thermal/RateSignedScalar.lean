/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSignedIntegral

@[expose] public section

/-!
# The weighted mode variance identity
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem mode_variance (p : ℝ) (x y : ℂ) :
    let z := (1 - (p : ℂ)) * x + (p : ℂ) * y
    (1 - p) * ‖x‖ ^ 2 + p * ‖y‖ ^ 2 - ‖z‖ ^ 2 =
      (1 - p) * ‖x - z‖ ^ 2 + p * ‖y - z‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im]
  ring

theorem mode_variance_bound (p : ℝ) (hp : p ≤ 1) (x y : ℂ) (k : ℕ) :
    let z := (1 - (p : ℂ)) * x + (p : ℂ) * y
    p * (((k : ℝ) + 1) * ‖y - z‖ ^ 2) ≤
      (1 - p) * (((k : ℝ) + 1) * ‖x‖ ^ 2) + p * (((k : ℝ) + 1) * ‖y‖ ^ 2) -
        ((k : ℝ) + 1) * ‖z‖ ^ 2 := by
  let z := (1 - (p : ℂ)) * x + (p : ℂ) * y
  have hb := mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg ‖x - z‖)
  have h := mode_variance p x y
  have ht : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  dsimp only [z] at hb
  dsimp only at h ⊢
  linarith only [mul_nonneg ht hb, congrArg (fun r => ((k : ℝ) + 1) * r) h]
end Thermal.Stability.Rate
