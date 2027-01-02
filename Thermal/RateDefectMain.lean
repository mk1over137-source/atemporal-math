/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateDefectLaw

@[expose] public section

/-!
# Paying the cut error and retaining half the entropy coefficient

A linear charge for the unlabelled moment suffices. Both zero and
positive exceptional probability are allowed in this scalar step.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {k C N : ℝ}

theorem pay_moment (hk : 0 < k) (hC : 0 < C) (hN : 0 < N) :
    ∃ L : ℝ, 0 < L ∧ ∀ A F T H d p : ℝ, 0 ≤ d → 0 ≤ p →
      (∀ s : ℝ, 0 < s → A ≤ H / s + 8 * N * exp (4 * s) * d + 4 * N * p) →
      T + k * H ≤ F + C * A → T + k / 2 * H ≤ F + L * (d + p) := by
  let s := 2 * C / k
  have hs : 0 < s := by unfold s; positivity
  let B := 8 * N * exp (4 * s)
  have hb : 0 < B := by unfold B; positivity
  refine ⟨C * (B + 4 * N), by positivity, ?_⟩
  intro A F T H d p hd hp ha hf
  have ht : A ≤ H / s + B * d + 4 * N * p := ha s hs
  have he : C * (H / s) = k / 2 * H := by
    unfold s
    field_simp
  linarith only [he, hf, mul_le_mul_of_nonneg_left ht hC.le,
    mul_nonneg (mul_pos hC hb).le hp, mul_nonneg (mul_pos hC hN).le hd]
end Thermal.Stability.Rate
