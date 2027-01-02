/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.EqualDiskMeasure

@[expose] public section

/-!
# Orthogonality of rational functions with repeated disk parameters
-/

open MeasureTheory

noncomputable section

namespace Thermal.Rational

open Mobius
open scoped ComplexConjugate

/-- Malmquist functions with the positive scalar normalization left out. -/
def basis : {n : ℕ} → (Fin n → ℂ) → Fin n → ℂ → ℂ
  | 0, _, i => Fin.elim0 i
  | _+1, a, i => Fin.cases (motive := fun _ => ℂ → ℂ)
      (fun z => (1 - a 0 * z)⁻¹)
      (fun j z => (z - conj (a 0)) * (1 - a 0 * z)⁻¹ * basis (Fin.tail a) j z) i

variable {n : ℕ}

theorem basis_zero (a : Fin (n+1) → ℂ) (z : ℂ) :
    basis a 0 z = (1 - a 0 * z)⁻¹ := by rw [basis, Fin.cases_zero]

theorem basis_succ (a : Fin (n+1) → ℂ) (j : Fin n) (z : ℂ) :
    basis a j.succ z = (z - conj (a 0)) * (1 - a 0 * z)⁻¹ * basis (Fin.tail a) j z := by
  rw [basis, Fin.cases_succ]

private theorem differentiable_inv {w : ℂ} (hw : ‖w‖ < 1) :
    DifferentiableOn ℂ (fun z : ℂ => (1 - w * z)⁻¹) (Metric.closedBall 0 1) := by
  have h : DifferentiableOn ℂ (fun z : ℂ => 1 - w * z) (Metric.closedBall 0 1) := by
    fun_prop
  exact h.inv fun z hz => denominator hw (by simpa [Metric.mem_closedBall] using hz)

private theorem basis_diff (a : Fin n → ℂ) (ha : ∀ i, ‖a i‖ < 1) (i : Fin n) :
    DifferentiableOn ℂ (basis a i) (Metric.closedBall 0 1) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      rw [show basis a 0 = _ from funext (basis_zero a)]
      exact differentiable_inv (ha 0)
    | succ j =>
      rw [show basis a j.succ = _ from funext (basis_succ a j)]
      exact ((differentiableOn_id.sub (differentiableOn_const _)).mul
        (differentiable_inv (ha 0))).mul (ih (Fin.tail a) (fun k => ha k.succ) j)

theorem basis_continuous (a : Fin n → ℂ) (ha : ∀ i, ‖a i‖ < 1) (i : Fin n) :
    Continuous fun z : Circle => basis a i z :=
  (basis_diff a ha i).continuousOn.comp_continuous continuous_subtypeVal
    fun z => by simp [Metric.mem_closedBall]

private theorem base_norm (a : Fin (n+1) → ℂ) (ha : ‖a 0‖ < 1) (z : Circle) :
    conj (basis a 0 z) * basis a 0 z =
      K (a 0) z • (((1 - ‖a 0‖^2)⁻¹ : ℝ) : ℂ) := by
  rw [basis_zero, Complex.conj_mul', norm_inv, ← Complex.ofReal_pow, Complex.real_smul,
    ← Complex.ofReal_mul, K, inv_pow, div_mul_eq_mul_div, mul_inv_cancel₀ (numerator ha).ne',
    one_div]

variable (ν : Measure Circle) [ν.IsHaarMeasure]

private theorem first_norm (a : Fin (n+1) → ℂ) (ha : ‖a 0‖ < 1) :
    (∫ z : Circle, conj (basis a 0 z) * basis a 0 z ∂ν) =
    ((ν.real Set.univ * (1 - ‖a 0‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
  simp_rw [base_norm a ha]
  rw [formula ν ha (f := fun _ => _) (differentiable_const _).diffContOnCl,
    Complex.real_smul, Complex.ofReal_mul]

private theorem first_tail (a : Fin (n+1) → ℂ) (ha : ∀ i, ‖a i‖ < 1) (j : Fin n) :
    (∫ z : Circle, conj (basis a 0 z) * basis a j.succ z ∂ν) = 0 := by
  let c : ℂ := ((1 - ‖a 0‖ ^ 2 : ℝ)⁻¹ : ℝ)
  let f (z : ℂ) := c * (z - conj (a 0)) * basis (Fin.tail a) j z
  have hf : DiffContOnCl ℂ f (Metric.ball 0 1) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball 0 one_ne_zero]
    exact ((differentiableOn_const c).mul
      (differentiableOn_id.sub (differentiableOn_const _))).mul
        (basis_diff (Fin.tail a) (fun k => ha k.succ) j)
  have he (z : Circle) : conj (basis a 0 z) * basis a j.succ z = K (a 0) z • f z := by
    have hu : conj (basis a 0 z) * basis a 0 z = (K (a 0) z : ℂ) * c := by
      rw [base_norm a (ha 0), Complex.real_smul]
    unfold f
    rw [basis_succ, ← basis_zero, Complex.real_smul, ← mul_assoc (K _ _ : ℂ),
      ← mul_assoc (K _ _ : ℂ), ← hu]
    ring
  simp_rw [he]
  rw [formula ν (ha 0) hf]
  simp [f]

private theorem tail_product (a : Fin (n+1) → ℂ) (ha : ‖a 0‖ < 1)
    (i j : Fin n) (z : Circle) :
    conj (basis a i.succ z) * basis a j.succ z =
      conj (basis (Fin.tail a) i z) * basis (Fin.tail a) j z := by
  have he : ‖((z : ℂ) - conj (a 0)) * (1 - a 0 * (z : ℂ))⁻¹‖ = 1 := by
    rw [norm_mul, norm_inv, norm_numerator,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr (denominator ha (Circle.norm_coe z).le))]
  rw [basis_succ, basis_succ, map_mul, mul_mul_mul_comm, Complex.conj_mul', he]
  simp

/-- Orthogonal evaluation of the Malmquist system for arbitrary finite Haar mass. -/
theorem moments (a : Fin n → ℂ) (ha : ∀ i, ‖a i‖ < 1) (i j : Fin n) :
    (∫ z : Circle, conj (basis a i z) * basis a j z ∂ν) =
      if i = j then ((ν.real Set.univ * (1 - ‖a i‖ ^ 2)⁻¹ : ℝ) : ℂ) else 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases <;> cases j using Fin.cases
    · rw [ite_eq_left rfl, first_norm ν a (ha 0)]
    · rw [ite_eq_right (Fin.succ_ne_zero _).symm, first_tail ν a ha]
    · rename_i i
      rw [ite_eq_right (Fin.succ_ne_zero _)]
      have h := congrArg conj (first_tail ν a ha i)
      rw [← integral_conj, map_zero] at h
      simpa only [map_mul, starRingEnd_self_apply, mul_comm] using h
    · rename_i i j
      simp_rw [tail_product a (ha 0)]
      simpa only [Fin.succ_inj, Fin.tail] using ih (Fin.tail a) (fun k => ha k.succ) i j

end Thermal.Rational
