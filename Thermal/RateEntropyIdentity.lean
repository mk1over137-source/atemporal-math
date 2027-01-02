/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEntropyData

@[expose] public section

/-!
# Curvature at a fixed Euler index
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem eulerD_derivative (N : ℕ) {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    HasDerivAt (eulerD N a) (eulerDD N a x) x := by
  have hs : HasDerivAt (fun y => ∑ i ∈ Finset.range (N + 1), a / (1 + a * y + i))
      (-(eulerDD N a x)) x := by
    rw [eulerDD, ← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum (A := fun (i : ℕ) y => a / (1 + a * y + i)) ?_
    intro i _
    have h : 1 + a * x + i ≠ 0 := by positivity
    simpa only [zero_mul, zero_sub, ← neg_div, sq] using
      (hasDerivAt_const x a).fun_div (eulerAffine i) h
  have h := hs.const_sub (a * log N)
  rw [neg_neg] at h
  exact h

theorem eulerDD_scaled (N : ℕ) (a x : ℝ) :
    x ^ 2 * eulerDD N a x = eulerP N (a * x) := by
  rw [eulerDD, eulerP, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show 1 + a * x + i = a * x + (i + 1 : ℝ) by ring, ← mul_div_assoc, mul_pow,
    mul_comm (x ^ 2)]
end Thermal.Stability.Rate
