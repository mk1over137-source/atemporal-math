/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LatticeDensity

/-! # Uniform finite-size bounds on integer atom probabilities and gradients -/

open MeasureTheory Filter Topology
open scoped FourierTransform Real

namespace LatticeLimit
noncomputable section

/-- A bound on one closed frequency period at a positive real scale. -/
def Decay (μ : ProbabilityMeasure ℤ) (T a c C : ℝ) : Prop :=
  ∀ s : ℝ, |s| ≤ T / 2 →
    ‖charFun (scaled μ T) (2 * π * s)‖ ≤ C * Real.exp (-c * ‖s‖ ^ a)

/-- A common constant, independent of the integer distribution and its scale. -/
def cost (a c C : ℝ) (j : ℕ) : ℝ :=
  ∫ s : ℝ, (2*π)^j * (‖s‖^j * (C * Real.exp (-c * ‖s‖ ^ a)))

variable {μ : ProbabilityMeasure ℤ} {T a c C : ℝ}

/-- All orders, without a weak convergence hypothesis. -/
theorem Decay.difference_bound (hd : Decay μ T a c C) (hT : 0 < T)
    (ha : 0 < a) (hc : 0 < c) (j : ℕ) (k : ℤ) :
    ‖difference^[j] (mass μ) k‖ ≤ cost a c C j / T ^ (j+1) := by
  rw [le_div_iff₀ (by positivity),mul_comm]
  have he := congrArg norm (inversion_difference hT.le (summable_mass μ) j k)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hT.le] at he
  rw [← he]
  apply (Real.norm_fourier_le_integral_norm _ _).trans
  apply integral_mono (integrable_window_pow T (mass μ) j).norm
    ((integrable_envelope ha hc C j).const_mul ((2*π)^j))
  intro s
  change ‖symbol T s ^ j * window T (mass μ) s‖ ≤
    (2*π)^j * (‖s‖^j * (C * Real.exp (-c * ‖s‖^a)))
  rw [norm_mul,norm_pow,← mul_assoc,← mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_symbol_le _ _) j)
    (norm_window_mass_le _ hd hT.le s) (norm_nonneg _) (by positivity)

/-- The real point probability of the integer k. -/
def atom (μ : ProbabilityMeasure ℤ) (k : ℤ) : ℝ := (μ : Measure ℤ).real {k}

theorem Decay.atom_bound (hd : Decay μ T a c C) (hT : 0 < T)
    (ha : 0 < a) (hc : 0 < c) (k : ℤ) :
    atom μ k ≤ cost a c C 0 / T := by
  have h := hd.difference_bound hT ha hc 0 k
  simpa [mass,atom, Real.norm_of_nonneg measureReal_nonneg] using h

theorem Decay.gradient (hd : Decay μ T a c C) (hT : 0 < T)
    (ha : 0 < a) (hc : 0 < c) (k : ℤ) :
    |atom μ (k+1) - atom μ k| ≤ cost a c C 1 / T^2 := by
  have h := hd.difference_bound hT ha hc 1 k
  simpa [mass, difference, atom, ← Complex.ofReal_sub, Real.norm_eq_abs] using h

end
end LatticeLimit
