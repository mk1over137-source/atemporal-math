/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateDefectControl

@[expose] public section

/-!
# Singleton threshold and comparison scale at zero coupling
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem threshold_at_zero {n : ℕ} (hn : 2 ≤ n) :
    threshold n 0 = (n - 1 : ℝ) * log (n / (n - 1 : ℝ)) ∧ 0 < threshold n 0 := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hm : 0 < (n - 1 : ℝ) := sub_pos.mpr hn'
  have ho : 0 < (n : ℝ) := one_pos.trans hn'
  have h (k : ℕ) : dysonCost k 0 = k * log k := by simp [dysonCost, angleCost]
  have he : threshold n 0 = (n - 1 : ℝ) * log (n / (n - 1 : ℝ)) := by
    rw [threshold, h, h, h, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, log_one,
      log_div ho.ne' hm.ne']
    ring
  refine ⟨he, ?_⟩
  rw [he]
  exact mul_pos hm (log_pos ((one_lt_div hm).mpr (sub_lt_self _ one_pos)))

theorem scale_at_zero (t : ℝ) : scale 0 t = 1 := by
  simp [scale]

end Thermal.Stability.Rate
