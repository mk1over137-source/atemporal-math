/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateBalanceMoment

@[expose] public section

/-!
# A small difference on a finite grid
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem small_drop {N : ℕ} {ε : ℝ} (f : ℕ → ℝ) (h : f 0 < N * ε) (hN : 0 ≤ f N) :
    ∃ j < N, f j - f (j + 1) < ε := by
  by_contra! hb
  have he (j : ℕ) (hj : j ≤ N) : f j + j * ε ≤ f 0 := by
    induction j with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ]
      linarith only [ih (Nat.le_of_succ_le hj), hb i hj]
  linarith only [h, he N le_rfl, hN]

theorem small_annulus {f : ℝ → ℝ} {b ε : ℝ} {N : ℕ}
    (h0 : 0 < b) (h1 : b ≤ 1) (h : f (1 / 2) < N * ε)
    (hend : 0 ≤ f (b ^ N / 2)) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 / 2 ∧ b ^ N / 2 ≤ b * R ∧ f R - f (b * R) < ε := by
  obtain ⟨j, hj, hd⟩ := small_drop (N := N) (ε := ε) (fun j => f (b ^ j / 2))
    (by simpa only [pow_zero] using h) hend
  have hr : b * (b ^ j / 2) = b ^ (j + 1) / 2 := by rw [pow_succ', mul_div_assoc]
  refine ⟨b ^ j / 2, by positivity, ?_, ?_, ?_⟩
  · exact div_le_div_of_nonneg_right (pow_le_one₀ h0.le h1) (by norm_num)
  · rw [hr]
    exact div_le_div_of_nonneg_right (pow_le_pow_of_le_one h0.le h1 hj) (by norm_num)
  · rw [hr]
    exact hd
end Thermal.Stability.Rate
