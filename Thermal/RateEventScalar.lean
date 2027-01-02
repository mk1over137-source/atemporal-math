/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEventMap

@[expose] public section

/-!
# One smallness condition for both nominal errors and the charge
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem selected_constants {N C ε : ℝ} (hN : 0 < N) (hC : 0 < C) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ J d p : ℝ, 0 ≤ J → 0 ≤ d →
      J + N * d < δ → p < δ → 2 * N * p + J + 4 * N * d ≤ 1 / 4 ∧
        C * (4 * J + 2 * N * d) ≤ ε / 2 := by
  let δ := min (1 / 2) (min ((1 / 4) / (2 * N + 4)) ((ε / 2) / (4 * C)))
  have hp : 0 < δ := by unfold δ; positivity
  refine ⟨δ, hp, min_le_left _ _, ?_⟩
  intro J d p hj hd he hh
  have hl := (le_div_iff₀ (by positivity : 0 < 2 * N + 4)).mp
    (show δ ≤ (1 / 4) / (2 * N + 4) from (min_le_right _ _).trans (min_le_left _ _))
  have hr := (le_div_iff₀ (by positivity : 0 < 4 * C)).mp
    (show δ ≤ (ε / 2) / (4 * C) from (min_le_right _ _).trans (min_le_right _ _))
  constructor
  · linarith only [hl, he, hj, mul_lt_mul_of_pos_left hh hN, mul_nonneg hN.le hd]
  · linarith only [hr, mul_lt_mul_of_pos_left he hC, mul_nonneg hC.le (mul_nonneg hN.le hd)]
end Thermal.Stability.Rate
