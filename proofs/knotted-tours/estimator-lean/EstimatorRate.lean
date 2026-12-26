/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this proof for the Hamiltonian knots manuscript.
-/
import EstimatorResult

/-! # Explicit constants for the powers of the frequency cutoff -/

open MeasureTheory LatticeLimit Set
open scoped ProbabilityTheory Real
namespace DensityEstimate
noncomputable section

/-- A constant independent of the time resolution, block cutoff,
sample size and bandwidth. The time error is assumed at most A/M. -/
def rateConstant (C c K A : ℝ) : ℝ :=
  max (max ((2*π)^2*A) (2*blockCost K 1)) (max 2 (tailCost C c))

theorem rateConstant_pos (C c K A : ℝ) : 0 < rateConstant C c K A :=
  lt_max_of_lt_right (lt_max_of_lt_left (by norm_num))

theorem risk_rate {M N : ℕ} {B U : ℝ} (hB : 0 ≤ B) (hU : 0 ≤ U) (C c K A : ℝ) :
    risk C c K U (A/M) B N ≤ rateConstant C c K A *
      (B^3/M + B^5*U + B/Real.sqrt N + Real.exp (-(c/2)*B^(1/6:ℝ))) := by
  let R := rateConstant C c K A
  have ha : (2*π)^2*A ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hb : 2*blockCost K 1 ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hn : 2 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have ht : tailCost C c ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have h := add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ B^3/(M:ℝ)))
    (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ B^5*U)))
    (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ B/Real.sqrt N)))
    (mul_le_mul_of_nonneg_right ht (Real.exp_pos (-(c/2)*B^(1/6:ℝ))).le)
  simp only [← mul_add] at h
  refine le_trans (le_of_eq ?_) h
  unfold risk blockCost
  ring

end
end DensityEstimate
