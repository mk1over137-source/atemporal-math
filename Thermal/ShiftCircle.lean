/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Assisted by OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The angular correction for a single pair

These calculations are pointwise away from collisions. The integration by
parts and the integrability of the differentiated weight are separate issues.
-/

open scoped ComplexConjugate InnerProductSpace
open Complex (I)

namespace Thermal

/-- Under the transposition of two coordinates on the circle, the
coefficient of the divided difference becomes its conjugate. -/
theorem circle_swap_coefficient (z w : Circle) :
    conj ((z : ℂ) / ((z : ℂ) - w)) = (w : ℂ) / ((w : ℂ) - z) := by
  rw [map_div₀, map_sub, ← Circle.coe_inv_eq_conj, ← Circle.coe_inv_eq_conj,
    Circle.coe_inv, Circle.coe_inv]
  have hz := Circle.coe_ne_zero z
  have hw := Circle.coe_ne_zero w
  rw [show (z : ℂ)⁻¹ - (w : ℂ)⁻¹ = (w - (z : ℂ)) / ((z : ℂ) * w) by field_simp]
  rw [div_div_eq_mul_div]
  congr 1
  field_simp

/-- Evaluate the real inner product in the derivative of the squared chord. -/
theorem angular_factor (z d : ℂ) :
    -I * (((2 * ⟪d, I * z⟫_ℝ) / ‖d‖ ^ 2 : ℝ) : ℂ) =
      z / d - conj (z / d) := by
  by_cases hd : d = 0
  · simp [hd]
  rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply, Complex.ofReal_div,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  change -I * (((2 * (I * z * conj d).re : ℝ) : ℂ) / _) = _
  rw [← Complex.add_conj, map_mul, map_mul, Complex.conj_I, starRingEnd_self_apply, map_div₀]
  have hdc : conj d ≠ 0 := by simpa using hd
  field_simp
  ring_nf
  simp [Complex.I_sq]
  ring

/-- The logarithmic derivative of a chord factor cancels the skew part
of the multiplication coefficient in the reflected derivative. -/
theorem circle_log_cancellation (γ x : ℝ) (w : Circle) (hx : Circle.exp x ≠ w) :
    -I * ((deriv (fun t : ℝ => γ * Real.log (‖(Circle.exp t : ℂ) - w‖ ^ 2)) x : ℝ) : ℂ) +
      γ * (conj ((Circle.exp x : ℂ) / ((Circle.exp x : ℂ) - w)) -
        (Circle.exp x : ℂ) / ((Circle.exp x : ℂ) - w)) = 0 := by
  have hz : HasDerivAt (fun t : ℝ => (Circle.exp t : ℂ)) (I * Circle.exp x) x := by
    rw [mul_comm I]
    refine (show HasDerivAt (fun t : ℂ => Complex.exp (t * I))
      (Complex.exp (x * I) * I) x from ?_).comp_ofReal
    simpa using ((hasDerivAt_id' (x : ℂ)).mul_const I).cexp
  have hne : (Circle.exp x : ℂ) - w ≠ 0 := sub_ne_zero.mpr fun h => hx (Subtype.ext h)
  have h := (((hz.sub_const (w : ℂ)).norm_sq).log
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))).const_mul γ
  rw [h.deriv, Complex.ofReal_mul, mul_left_comm (-I), angular_factor _ _]
  ring

end Thermal
