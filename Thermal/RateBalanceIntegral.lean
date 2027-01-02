/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateBalanceEstimate

@[expose] public section

/-!
# The width controlled by the two errors
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem cutError_floor {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {d : ℝ}
    {S : Set Circle} {u : Circle → ℝ} (hν : ν.real Set.univ = 2 * π)
    (hm : 0 < m) (hd : 0 < d) (hd' : d ≤ 1) (hS : MeasurableSet S) (hu : Integrable u ν) :
    d / 2 ≤ cutError ν m S u (-south d) (south d) := by
  have hb := south_interior hd hd'
  have ha : ‖-south d‖ < 1 := by rwa [norm_neg]
  have hi := ((hu.indicator hS).sub (poissonP_int (ν := ν) ha)).abs
  have hj := ((hu.indicator hS.compl).sub ((poissonP_int hb).const_mul (m : ℝ))).abs
  have h := integral_mono (integrable_const _) (hi.add hj) (cutError_floor_at hm hd hd' S u)
  rw [integral_const, smul_eq_mul, hν, mul_inv_cancel_left₀ two_pi_pos.ne', integral_add' hi hj] at h
  exact h
end Thermal.Stability.Rate
