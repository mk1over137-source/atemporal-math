/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEntropyBound

@[expose] public section

/-!
# Cancellation of the one-particle contribution
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem dysonCost_adjust (n : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    dysonCost n γ = splitAdjust γ n + log n.factorial +
      n * (γ * log (2 * π) - log (Gamma (1 + γ))) := by
  have h := Gamma_pos_of_pos (show 0 < 1 + γ * n by positivity)
  have h₁ := Gamma_pos_of_pos (show 0 < 1 + γ by positivity)
  rw [dysonCost, angleCost, splitAdjust, log_div h.ne' (pow_pos h₁ n).ne',
    log_pow, add_comm 1 (n : ℝ), Gamma_nat_eq_factorial]
  ring

theorem split_factorial {n k l : ℕ} (hn : n = k + l) :
    log n.factorial = log (n.choose k) + log k.factorial + log l.factorial := by
  have hk : k ≤ n := by omega
  have h := Nat.choose_mul_factorial_mul_factorial hk
  rw [show n - k = l by omega] at h
  have hc : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  rw [← h, Nat.cast_mul, Nat.cast_mul, log_mul (by positivity) (by positivity),
    log_mul hc.ne' (by positivity)]
end Thermal.Stability.Rate
