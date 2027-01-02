/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Assisted by OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.OuterFourier
public import Thermal.OuterExp
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

open Filter Topology
open scoped Real ComplexConjugate ContDiff
open Complex (I)

/-!
# A scalar outer factor on the circle

The first weighted moment of the coefficients permits termwise
differentiation on the boundary. It identifies the Euler series of
the exponential through the ordinary chain rule.
-/

noncomputable section

namespace Thermal.Outer

private theorem circle_pow_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (Circle.exp t : ℂ) ^ k) (I * k * (Circle.exp x : ℂ) ^ k) x := by
  have h := ((((hasDerivAt_id' (x : ℂ)).mul_const I).const_mul (k : ℂ)).cexp).comp_ofReal
  simp only [Complex.exp_natCast_mul, one_mul] at h
  simpa only [Circle.coe_exp, mul_comm, mul_left_comm, mul_assoc] using h

/-- Angular differentiation agrees with the Euler series times the imaginary unit. -/
theorem Series.hasDerivAt {f : Circle → ℂ} (s : Series f) (x : ℝ) :
    HasDerivAt (fun t => f (Circle.exp t)) (I * s.euler (Circle.exp x)) x := by
  have h : (fun t : ℝ => f (Circle.exp t)) =
      fun t => ∑' k : ℕ, s.coeff k * (Circle.exp t : ℂ) ^ k :=
    funext fun t => (s.eval _).tsum_eq.symm
  rw [h, Series.euler, ← tsum_mul_left]
  refine hasDerivAt_tsum
    (g := fun k t => s.coeff k * (Circle.exp t : ℂ) ^ k)
    (g' := fun k t => I * ((k : ℂ) * s.coeff k * (Circle.exp t : ℂ) ^ k))
    (y₀ := x) s.degree (fun k t => ?_) (fun k t => ?_) ((s.eval (Circle.exp x)).summable) x
  · convert! (circle_pow_deriv k t).const_mul (s.coeff k) using 1
    ring
  · simp

theorem Series.scale {f : Circle → ℂ} (s : Series f) (z : Circle) :
    s.exponential.euler z = Complex.exp (f z) * s.euler z := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  have h := (s.exponential.hasDerivAt t).unique ((s.hasDerivAt t).cexp)
  apply mul_left_cancel₀ Complex.I_ne_zero
  exact h.trans (by ring)

/-- Split the angular logarithm of a positive density and exponentiate both
signs to obtain absolutely convergent analytic series for the factor and its inverse. -/
def factor {p : Circle → ℝ} (h : ∀ z, 0 < p z)
    (hs : ContDiff ℝ 3 (fun t : ℝ => p (Circle.exp t))) : Factor p :=
  let f := fun t : ℝ => (Real.log (p (Circle.exp t)) : ℂ)
  have hf : ContDiff ℝ 3 f := Complex.ofRealCLM.contDiff.comp (hs.log (fun _ => (h _).ne'))
  have hp : Function.Periodic f (2 * π) := fun t => by simp only [f, Circle.periodic_exp t]
  let a := halfSeries hf hp
  { g := half f
    a := a
    b := a.exponential
    inv := a.neg.exponential
    scale := a.scale
    modulus := by
      intro z
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      have r := half_re hf hp (fun _ => Complex.conj_ofReal _) t
      rw [Complex.norm_exp, sq, ← Real.exp_add, ← two_mul, r]
      exact Real.exp_log (h _) }

end Thermal.Outer
