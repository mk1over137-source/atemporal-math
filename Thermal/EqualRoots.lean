/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.AngularGraph
public import Thermal.EqualRootsVieta
public import Thermal.EqualRootsDisk

@[expose] public section

/-!
# A power-sum character from torus moments
-/

open MeasureTheory

noncomputable section

namespace Thermal.Angle

open MvPolynomial

variable {n : ℕ} (μ : Measure (Fin n → Circle)) [IsFiniteMeasure μ]

private def momentMap : MvPolynomial (Fin n) ℂ →ₗ[ℂ] ℂ where
  toFun p := (μ.real Set.univ : ℂ)⁻¹ * ∫ x, ev p x ∂μ
  map_add' p q := by
    have hi (r : MvPolynomial (Fin n) ℂ) : Integrable (ev r) μ :=
      (ev r).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp only [map_add, add_apply, integral_add (hi p) (hi q), mul_add]
  map_smul' c p := by
    simp only [map_smul, smul_apply, integral_const_mul, RingHom.id_apply,
      smul_eq_mul, mul_left_comm]

/-- If integration of polynomial tests makes each analytic power sum act
as a scalar, the scalars themselves are power sums of one fixed tuple. -/
theorem power_roots (hμ : μ ≠ 0) {c : ℕ → ℂ} (hc : ∀ k : ℕ,
    ∀ q : MvPolynomial (Fin n) ℂ, (∫ x, (∑ i, (x i : ℂ)^(k+1)) * ev q x ∂μ) =
    c k * (∫ x, ev q x ∂μ)) :
    ∃ a : Fin n → ℂ, ∀ k, c k = ∑ i, (a i)^(k+1) := by
  refine power_roots_linear (momentMap μ) ?_ ?_
  · have h : NeZero μ := ⟨hμ⟩
    have hv : (μ.real Set.univ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr measureReal_univ_ne_zero
    simp only [momentMap, LinearMap.coe_mk, AddHom.coe_mk, map_one, one_apply,
      integral_const, Complex.real_smul, mul_one, inv_mul_cancel₀ hv]
  · intro k q
    have he (x : Fin n → Circle) :
        ev (psum (Fin n) ℂ (k+1)) x = ∑ i, (x i : ℂ)^(k+1) := by
      change eval (fun i => (x i : ℂ)) _ = _
      simp [psum]
    simp only [momentMap, LinearMap.coe_mk, AddHom.coe_mk, map_mul, mul_apply, he,
      hc, mul_left_comm]

end Thermal.Angle
