/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSequenceControl

@[expose] public section

/-!
# The finite Euler approximation on affine arguments
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

/-- Finite approximation to log Γ(1+ax). -/
def eulerLog (N : ℕ) (a x : ℝ) : ℝ :=
  BohrMollerup.logGammaSeq (1 + a * x) N

/-- Its first derivative. -/
def eulerD (N : ℕ) (a x : ℝ) : ℝ :=
  a * log N - ∑ i ∈ Finset.range (N + 1), a / (1 + a * x + i)

/-- Its second derivative. -/
def eulerDD (N : ℕ) (a x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (N + 1), a ^ 2 / (1 + a * x + i) ^ 2

theorem eulerAffine {a x : ℝ} (i : ℕ) :
    HasDerivAt (fun y : ℝ => 1 + a * y + i) a x := by
  simpa only [mul_one] using (((hasDerivAt_id' x).const_mul a).const_add 1).add_const (i : ℝ)

theorem eulerLog_derivative (N : ℕ) {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    HasDerivAt (eulerLog N a) (eulerD N a x) x := by
  have h : HasDerivAt (fun y : ℝ => 1 + a * y) a x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul a).const_add 1
  apply ((h.mul_const (log N)).add_const (log (N.factorial : ℝ))).fun_sub
  refine HasDerivAt.fun_sum (A := fun (i : ℕ) y => log (1 + a * y + i)) ?_
  intro i _
  exact (eulerAffine i).log (show 1 + a * x + i ≠ 0 by positivity)
end Thermal.Stability.Rate
