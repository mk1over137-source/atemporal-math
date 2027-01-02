/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingDefs

@[expose] public section

/-!
# Bounds on the entropy offset and the splitting threshold

The log Gamma increment in both quantities lies between two adjacent
unit slopes scaled by the increment length. The remaining discrete
second difference is bounded using the tangent inequality for log.
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {γ m : ℝ}

/-- A unit step in log Gamma is exactly the logarithm of the left endpoint. -/
private theorem logGamma_unit {x : ℝ} (hx : 0 < x) :
    log (Gamma (x + 1)) = log x + log (Gamma x) := by
  rw [Gamma_add_one hx.ne', log_mul hx.ne' (Gamma_pos_of_pos hx).ne']

/-- Bound a fractional step between the preceding and following full steps.
The real base point need not be an integer. -/
private theorem logGamma_step {x : ℝ} (hx : 0 < x) (hγ : 0 < γ) (hg : γ ≤ 1) :
    γ * log x ≤ log (Gamma (x + 1 + γ)) - log (Gamma (x + 1)) ∧
    log (Gamma (x + 1 + γ)) - log (Gamma (x + 1)) ≤ γ * log (x + 1) := by
  constructor
  · have h := (convexOn_iff_slope_mono_adjacent.mp convexOn_log_Gamma).2
      (x := x) (y := x + 1) (z := x + 1 + γ) hx
      (show 0 < x + 1 + γ by positivity) (lt_add_one x) (lt_add_of_pos_right _ hγ)
    simp only [Function.comp_apply, add_sub_cancel_left, div_one] at h
    rw [logGamma_unit hx, add_sub_cancel_right, le_div_iff₀ hγ, mul_comm] at h
    rwa [logGamma_unit hx]
  · have h := convexOn_log_Gamma.2 (x := x + 1) (y := x + 1 + 1)
      (show 0 < x + 1 by positivity)
      (show 0 < x + 1 + 1 by positivity) (sub_nonneg.mpr hg) hγ.le (sub_add_cancel 1 γ)
    simp only [Function.comp_apply, smul_eq_mul] at h
    rw [show (1 - γ) * (x + 1) + γ * (x + 1 + 1) = x + 1 + γ by ring,
      logGamma_unit (show 0 < x + 1 by positivity)] at h
    linarith only [h]

/-- Scale the log Gamma step to the two successive particle counts. -/
private theorem count_step (hm : 0 < m) (hγ : 0 < γ) (hg : γ ≤ 1) :
    γ * (log γ + log m) ≤ log (Gamma (1 + γ * (m + 1))) - log (Gamma (1 + γ * m)) ∧
    log (Gamma (1 + γ * (m + 1))) - log (Gamma (1 + γ * m)) ≤ γ * log (m + 1) := by
  have hp := mul_pos hγ hm
  rw [show 1 + γ * (m + 1) = γ * m + 1 + γ by ring, add_comm 1 (γ * m),
    ← log_mul hγ.ne' hm.ne']
  obtain ⟨hl, hu⟩ := logGamma_step hp hγ hg
  exact ⟨hl, hu.trans (mul_le_mul_of_nonneg_left
    (log_le_log (by positivity) (add_le_add_left (mul_le_of_le_one_left hm.le hg) _)) hγ.le)⟩

/-- The tangent at a bounds the log increment to b in either direction. -/
private theorem log_tangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * (log b - log a) ≤ b - a := by
  rw [← log_div hb.ne' ha.ne']
  apply (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hb ha)) ha.le).trans
  rw [mul_sub, mul_div_cancel₀ _ ha.ne', mul_one]

/-- The weighted second difference is nonnegative and at most four.
Multiplying by m first preserves the cancellation of the linear terms. -/
private theorem curvature_bound (hm : 1 < m) (hγ : 0 ≤ γ) (hg : γ ≤ 1) :
    let d := (m - 1) * log (m - 1) + (m + 1) * log (m + 1) - 2 * m * log m
    0 ≤ (1 + m * γ) * d ∧ (1 + m * γ) * d ≤ 4 := by
  intro d
  have hp := zero_lt_one.trans hm
  have hl := sub_pos.mpr hm
  have hu : 0 < m + 1 := by positivity
  have hd : 0 ≤ d := by
    dsimp [d]
    linarith only [log_tangent hl hp, log_tangent hu hp]
  have hd' : m * d ≤ 2 := by
    dsimp [d]
    linarith only [mul_le_mul_of_nonneg_left (log_tangent hp hl) hl.le,
      mul_le_mul_of_nonneg_left (log_tangent hp hu) hu.le]
  have hf : 1 + m * γ ≤ 2 * m := by linarith [mul_le_of_le_one_right hp.le hg]
  refine ⟨mul_nonneg (by positivity) hd, ?_⟩
  exact (mul_le_mul_of_nonneg_right hf hd).trans (by linarith only [hd'])

/-- Subtracting the reciprocal label factor leaves a logarithmic drift
with explicit errors independent of the count. -/
theorem offset_count_bounds {n : ℕ} (hn : 3 ≤ n) (hγ : 0 < γ) (hg : γ ≤ 1) :
    let l := log ((n : ℝ) - 1)
    (γ - 1) * l + γ * log γ - log (Gamma (1 + γ)) - 5 ≤ offset n γ ∧
    offset n γ ≤ (γ - 1) * l - log (Gamma (1 + γ)) := by
  let m := (n : ℝ) - 1
  have hm : 1 < m := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [m]
    linarith
  have he : m + 1 = (n : ℝ) := sub_add_cancel _ _
  have hp := zero_lt_one.trans hm
  have hn' : 0 < (n : ℝ) := by positivity
  have hl : log m ≤ log n := log_le_log hp (sub_le_self _ zero_le_one)
  have hu : log n - log m ≤ 1 := by
    have h := log_tangent hp hn'
    linarith only [he, h, mul_le_mul_of_nonneg_right hm.le (sub_nonneg.mpr hl)]
  have hs := count_step hp hγ hg
  rw [he] at hs
  have ht := curvature_bound hm hγ.le hg
  have ha := Gamma_pos_of_pos (show 0 < 1 + γ * n by positivity)
  have hb := Gamma_pos_of_pos (show 0 < 1 + γ by positivity)
  have hc := Gamma_pos_of_pos (show 0 < 1 + γ * m by positivity)
  dsimp only [offset]
  rw [log_div ha.ne' (mul_pos (mul_pos hn' hb) hc).ne',
    log_mul (mul_pos hn' hb).ne' hc.ne', log_mul hn'.ne' hb.ne']
  constructor
  · linarith only [hs.1, ht.2, hu]
  · linarith only [hs.2, ht.1, mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hg)]

/-- The same Gamma estimate cancels the logarithmic part of the
one-particle splitting cost. -/
theorem threshold_count_bound {n : ℕ} (hn : 2 ≤ n) (hγ : 0 < γ) (hg : γ ≤ 1) :
    threshold n γ ≤ 1 - γ - log (Gamma (1 + γ)) := by
  let m := (n : ℝ) - 1
  have hm : 0 < m := sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  have he : m + 1 = (n : ℝ) := sub_add_cancel _ _
  have hn' : 0 < (n : ℝ) := by positivity
  have hs := (count_step hm hγ hg).2
  rw [he] at hs
  have hl : m * (log n - log m) ≤ 1 := by linarith only [he, log_tangent hm hn']
  have hrec : log (Gamma (1 + n)) = log n + log (Gamma (1 + m)) := by
    rw [add_comm 1 (n : ℝ), logGamma_unit hn', add_comm 1 m, he]
  rw [threshold_adjust hγ (by omega)]
  unfold splitAdjust
  rw [mul_one, one_add_one_eq_two, Gamma_two, log_one]
  have hr : (n : ℝ) * log n = m * log n + log n := by dsimp [m]; ring
  linarith only [hs, hrec, mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hg),
    congrArg (fun x => (1 - γ) * x) hr]

end Thermal.Stability.Rate.Leading
