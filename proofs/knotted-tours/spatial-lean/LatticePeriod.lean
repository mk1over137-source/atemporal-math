/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LatticeEnvelope
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Summable majorant for the critical residue regime -/
open MeasureTheory Filter Real Topology
namespace LatticeLimit
noncomputable section

theorem progression (μ : ProbabilityMeasure ℤ) (u q : ℤ) (hq : q ≠ 0) :
    (μ : Measure ℤ).real {k | u ≡ k [ZMOD q]} = ∑' j : ℤ, atom μ (u+q*j) := by
  let S (j : ℤ) := ({u+q*j} : Set ℤ)
  have hd : Pairwise (Function.onFun Disjoint S) := by
    intro i j h
    simpa [S, hq] using h
  have he : {k | u ≡ k [ZMOD q]} = ⋃ j, S j := by
    ext k
    simp only [Set.mem_ofPred,Int.modEq_iff_dvd,dvd_def,Set.mem_iUnion,S,Set.mem_singleton_iff]
    exact ⟨fun ⟨j,hj⟩ => ⟨j, by linarith⟩, fun ⟨j,hj⟩ => ⟨j, by linarith⟩⟩
  simp only [he, measureReal_def, atom, measure_iUnion hd (fun j => MeasurableSet.singleton _)]
  exact (ENNReal.tsum_toReal_eq (f := fun j => (μ : Measure ℤ) (S j))
    (fun _ => measure_ne_top _ _))

theorem summable_weight (B : ℝ) : Summable (fun j : ℤ => B / (1 + (j:ℝ)^2)) := by
  have h := (Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).mul_left |B|
  apply Summable.of_norm_bounded_eventually h
  filter_upwards [eventually_cofinite_ne (0:ℤ)] with i hi
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < 1 + (i:ℝ)^2),← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith)

private theorem exp_bound_four {c : ℝ} (hc : 0 < c) (z : ℝ) :
    (1+z^2) * exp (-c * √|z|) ≤ (1+24/c^4) := by
  let t := c * √|z|
  have ht : 0 ≤ t := by unfold t; positivity
  have hx := pow_div_factorial_le_exp t ht 4
  have hy : t^4 = c^4 * z^2 := by
    unfold t
    rw [mul_pow, show √|z| ^ 4 = (√|z| ^ 2)^2 by ring, sq_sqrt (abs_nonneg _),sq_abs]
  rw [hy] at hx
  norm_num at hx
  have hw : z^2 ≤ 24/c^4 * exp t := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  change 1+z^2 ≤ (1+24/c^4)* exp t
  nlinarith [one_le_exp ht]

theorem weight_bound {x d M r z y c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hd : 0 < d) (hr : d ≤ r) (hx : |x| ≤ M)
    (hz : z = x + y*r) :
    C * exp (-c * √|z|) ≤
      (1 + 2*(1+M^2)/d^2)*C*(1+24/c^4) / (1+y^2) := by
  have hx' : x^2 ≤ M^2 := by simpa using (pow_le_pow_left₀ (abs_nonneg _) hx 2)
  have hh : y^2*d^2 ≤ 2*(1+M^2)*(1+z^2) := by
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hr 2) (sq_nonneg y)
    have h2 : (y*r)^2 ≤ 2*(x^2+z^2) := by rw [show y*r = z-x by linarith]; nlinarith [sq_nonneg (x+z)]
    rw [mul_pow] at h2
    nlinarith [sq_nonneg (M*z), sq_nonneg z]
  have h3 : 1+y^2 ≤ (1+2*(1+M^2)/d^2)*(1+z^2) := by
    rw [add_mul, div_mul_eq_mul_div]
    have h4 := (le_div_iff₀ (by positivity : 0 < d^2)).mpr hh
    linarith [sq_nonneg z]
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ C*exp (-c * √|z|))).trans ?_
  convert mul_le_mul_of_nonneg_left (exp_bound_four hc z)
    (by positivity : 0 ≤ (1+2*(1+M^2)/d^2)*C) using 1
  ring

end
end LatticeLimit
