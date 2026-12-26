/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LatticeGradient
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Polynomial Laplace integrals on the positive half-line -/

namespace LatticeLimit
open Filter MeasureTheory Set Topology
noncomputable section

/-- Polynomial times an exponential with complex rate. -/
def laplaceTerm (z : ℂ) (k : ℕ) (x : ℝ) := (x : ℂ)^k * Complex.exp (z*x)

variable {z : ℂ}

private theorem magnitude (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ‖laplaceTerm z k x‖ = x^(k:ℝ) * Real.exp (-(-z.re)*x) := by
  simp [laplaceTerm, Complex.norm_exp, Real.norm_of_nonneg hx]

theorem integrable_laplace (h : z.re < 0) (k : ℕ) :
    IntegrableOn (laplaceTerm z k) (Ioi 0) := by
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow
    (show -1 < (k : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) k])
    zero_lt_one (neg_pos.mpr h)
  refine hi.mono' (by unfold laplaceTerm; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [magnitude k (mem_Ioi.mp hx).le, Real.rpow_one]

private theorem vanishes (h : z.re < 0) (k : ℕ) :
    Tendsto (laplaceTerm z k) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply (tendsto_congr' _).mpr
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) _ (neg_pos.mpr h))
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx using magnitude _ hx

private theorem derivative (z : ℂ) (k : ℕ) (x : ℝ) :
    HasDerivAt (laplaceTerm z (k+1))
      (((k+1:ℕ) : ℂ)*laplaceTerm z k x + z*laplaceTerm z (k+1) x) x := by
  have d : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 x := by
    simpa using! Complex.ofRealCLM.hasDerivAt (x := x)
  convert! (d.pow (k+1)).mul (d.const_mul z).cexp using 1
  simp only [laplaceTerm,Pi.pow_apply,Nat.add_sub_cancel]
  ring

/-- Integration by parts, valid for arbitrary complex rates with negative real part. -/
theorem laplace_integral (h : z.re < 0) (k : ℕ) :
    ∫ x in Ioi 0, laplaceTerm z k x = (k.factorial : ℂ) / (-z)^(k+1) := by
  have hz : z ≠ 0 := fun e => by simp [e] at h
  induction k with
  | zero =>
    simp [laplaceTerm, integral_exp_mul_complex_Ioi h, div_eq_mul_inv]
  | succ k ih =>
    have h₁ := (integrable_laplace h k).const_mul ((k+1:ℕ):ℂ)
    have h₂ := (integrable_laplace h (k+1)).const_mul z
    have e := integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun x _ => derivative z k x) (h₁.add h₂) (vanishes h (k+1))
    rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul, ih] at e
    have e₀ : laplaceTerm z (k+1) 0 = 0 := by simp [laplaceTerm]
    rw [e₀, sub_zero] at e
    apply mul_left_cancel₀ hz
    rw [eq_neg_of_add_eq_zero_right e, Nat.factorial_succ, Nat.cast_mul,
      pow_succ _ (k+1)]
    field_simp

end
end LatticeLimit
