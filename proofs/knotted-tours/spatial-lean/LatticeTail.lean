/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LatticeShape
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Optimizing even moments gives a square-root exponential upper bound -/
open MeasureTheory Filter Real
namespace LatticeLimit
noncomputable section
variable {μ : ProbabilityMeasure ℤ} {T L K : ℝ}

/-- Even moments of the rescaled integer variable, with the factor four
from the order 2j absorbed in K. -/
def High (μ : ProbabilityMeasure ℤ) (T K : ℝ) : Prop :=
  ∀ j : ℕ, Integrable (fun i : ℤ => |(i:ℝ)/T| ^ (2*j)) (μ : Measure ℤ) ∧
    (∫ i : ℤ, |(i:ℝ)/T| ^ (2*j) ∂(μ : Measure ℤ)) ≤ (K * (j:ℝ)^2) ^ (2*j)

private theorem high_markov (hh : High μ T K) (hK : 0 < K) (k : ℤ)
    (j : ℕ) (hj : 4*K*(j:ℝ)^2 ≤ |(k:ℝ)/T|) :
    (μ : Measure ℤ).real {i | |(k:ℝ)| ≤ |(i:ℝ)|} ≤ exp (-j : ℝ) := by
  by_cases h : j = 0
  · simp [h]
  let a := |(k:ℝ)/T|
  have hpos : 0 < a := lt_of_lt_of_le (by positivity) hj
  have inc : {i : ℤ | |(k:ℝ)| ≤ |(i:ℝ)|} ⊆ {i : ℤ | a^(2*j) ≤ |(i:ℝ)/T|^(2*j)} := by
    intro i hi
    apply pow_le_pow_left₀ hpos.le
    unfold a
    rw [abs_div, abs_div]
    exact div_le_div_of_nonneg_right hi (abs_nonneg _)
  apply (measureReal_mono (μ := (μ : Measure ℤ)) inc).trans
  apply le_of_mul_le_mul_left _ (pow_pos hpos (2*j))
  apply (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall (fun i => by
    change 0 ≤ |(i:ℝ)/T| ^ (2*j)
    positivity)) (hh j).1 _).trans
  apply (hh j).2.trans
  calc
    _ ≤ (a/4)^(2*j) := pow_le_pow_left₀ (by positivity) (by unfold a; linarith) _
    _ = a^(2*j) * ((1/4:ℝ)^2)^j := by rw [div_eq_mul_one_div a, mul_pow, pow_mul (1/4:ℝ)]
    _ ≤ _ := by
      rw [show -(j:ℝ) = (j:ℝ)*(-1) by ring, exp_natCast_mul]
      gcongr
      rw [exp_neg, le_inv_comm₀ (by norm_num) (by positivity)]
      linarith [exp_one_lt_d9]

theorem High.tail (hh : High μ T K) (hK : 0 < K) (k : ℤ) :
    (μ : Measure ℤ).real {i | |(k:ℝ)| ≤ |(i:ℝ)|} ≤
      exp (1 - √|(k:ℝ)/T| / √(4*K)) := by
  let r := |(k:ℝ)/T| / (4*K)
  have hr : 0 ≤ r := by unfold r; positivity
  let j := ⌊√r⌋₊
  have hj : (j:ℝ)^2 ≤ r :=
    (pow_le_pow_left₀ (by positivity) (Nat.floor_le (sqrt_nonneg r)) 2).trans_eq (sq_sqrt hr)
  refine (high_markov hh hK k j ?_).trans ?_
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 4*K)).mp hj
  rw [← sqrt_div (abs_nonneg _), exp_le_exp]
  change -(⌊√r⌋₊:ℝ) ≤ 1 - √r
  linarith [Nat.lt_floor_add_one (√r)]

theorem High.upper (hh : High μ T K) (g : Gradient μ T L) (hK : 0 < K)
    (hL : 0 < L) (k : ℤ) :
    T * atom μ k ≤ √(4*L) * exp (1/2) * exp (-(1/(2*√(4*K))) * √|(k:ℝ)/T|) := by
  have hs := (g.atom_square hL k).trans
    (mul_le_mul_of_nonneg_left (hh.tail hK k) (by positivity))
  have he : 1 - √|(k:ℝ)/T| / √(4*K) =
      1/2 + -(1/(2*√(4*K))) * √|(k:ℝ)/T| +
      (1/2 + -(1/(2*√(4*K))) * √|(k:ℝ)/T|) := by ring
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_assoc, ← exp_add, mul_pow (√(4*L)), sq_sqrt (by positivity), sq (exp _), ← exp_add, ← he]
  exact hs

end
end LatticeLimit
