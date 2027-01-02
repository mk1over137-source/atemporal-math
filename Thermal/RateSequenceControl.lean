/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSequenceEstimate

@[expose] public section

/-!
# A uniform gap for the finite Euler curvatures
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem eulerP_gap (N : ℕ) {γ x R : ℝ}
    (hγ : 0 < γ) (hg : γ < 1) (hx : 0 < x) (hr : x ≤ R) :
    eulerMargin R * ((1 - γ) * x) ≤ eulerP N (γ * x) + (1 - γ) * x - eulerP N x := by
  have h₀ := mul_pos hγ hx
  have h₁ : γ * x < x := mul_lt_of_lt_one_left hx hg
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope (eulerP N) (eulerRate N) h₁
    (fun y hy => (eulerP_derivative N (h₀.trans_le hy.1)).continuousAt.continuousWithinAt)
    (fun y hy => eulerP_derivative N (h₀.trans hy.1))
  have hb := eulerRate_bound N (h₀.trans hs.1) (hs.2.le.trans hr)
  rw [he, div_le_iff₀ (sub_pos.mpr h₁)] at hb
  linarith only [hb]
end Thermal.Stability.Rate
