/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEntropyModel

@[expose] public section

/-!
# Interior derivatives and continuity at zero
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem eulerCorrect_continuous (N : ℕ) (c : ℝ) {γ x : ℝ} (hγ : 0 < γ) (hx : 0 ≤ x) :
    ContinuousAt (eulerCorrect N γ c) x := by
  have h := (eulerLog_derivative N hγ hx).continuousAt
  have h₁ := (eulerLog_derivative N zero_lt_one hx).continuousAt
  exact ((h.sub h₁).add (continuous_mul_log.continuousAt.const_mul (1 - γ))).sub
    (show ContinuousAt (fun y => c * y ^ 2 / 2) x by fun_prop)

theorem eulerCorrect_derivative (N : ℕ) (c : ℝ) {γ x : ℝ} (hγ : 0 < γ) (hx : 0 < x) :
    HasDerivAt (eulerCorrect N γ c) (eulerFirst N γ c x) x := by
  have h : HasDerivAt (fun y : ℝ => c * y ^ 2 / 2) (c * x) x := by
    convert (((hasDerivAt_id' x).fun_pow 2).const_mul c).div_const 2 using 1
    norm_num
    ring
  exact (((eulerLog_derivative N hγ hx.le).fun_sub
    (eulerLog_derivative N zero_lt_one hx.le)).fun_add
      ((hasDerivAt_mul_log hx.ne').const_mul (1 - γ))).fun_sub h

theorem eulerSecond_derivative (N : ℕ) (c : ℝ) {γ x : ℝ} (hγ : 0 < γ) (hx : 0 < x) :
    HasDerivAt (deriv (eulerCorrect N γ c)) (eulerSecond N γ c x) x := by
  have h : HasDerivAt (fun y : ℝ => c * y) c x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul c
  apply HasDerivAt.congr_of_eventuallyEq (f := eulerFirst N γ c)
  · exact (((eulerD_derivative N hγ hx.le).fun_sub
      (eulerD_derivative N zero_lt_one hx.le)).fun_add
      (((hasDerivAt_log hx.ne').add_const 1).const_mul (1 - γ))).fun_sub h
  · filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (eulerCorrect_derivative N c hγ hy).deriv
end Thermal.Stability.Rate
