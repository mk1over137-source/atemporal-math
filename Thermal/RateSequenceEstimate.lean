/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSequenceIdentity

@[expose] public section

/-!
# The finite derivative bound uniform in the truncation
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem eulerMargin_pos {x : ℝ} (hx : 0 < x) : 0 < eulerMargin x := by
  unfold eulerMargin
  positivity

theorem eulerMargin_anti {x R : ℝ} (hx : 0 < x) (hr : x ≤ R) :
    eulerMargin R ≤ eulerMargin x := by
  unfold eulerMargin
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith only [hr]) 3)
    (by linarith only [hr]) (by positivity) (by have := hx.trans_le hr; positivity)

theorem eulerRate_cap (N : ℕ) {x : ℝ} (hx : 0 < x) :
    eulerRate N x + eulerMargin x ≤ eulerCap (N + 1) x := by
  induction N with
  | zero => simp [eulerRate, eulerCap_one hx]
  | succ N ih =>
    have h : eulerSlope (N + 1) x ≤ eulerCap (N + 1 + 1) x - eulerCap (N + 1) x := by
      rw [eulerCap_step _ hx]
      exact le_add_of_nonneg_right (by positivity)
    have he : eulerRate (N + 1) x = eulerRate N x + eulerSlope (N + 1) x :=
      Finset.sum_range_succ _ _
    linarith only [ih, he, h]

theorem eulerRate_bound (N : ℕ) {x R : ℝ} (hx : 0 < x) (hr : x ≤ R) :
    eulerRate N x ≤ 1 - eulerMargin R := by
  linarith only [eulerMargin_anti hx hr, eulerRate_cap N hx, eulerCap_le (N + 1) hx]
end Thermal.Stability.Rate
