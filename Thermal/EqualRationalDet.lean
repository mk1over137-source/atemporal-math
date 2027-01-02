/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# The determinant of the Malmquist numerator basis
-/

noncomputable section

namespace Thermal.Rational

open Matrix Polynomial
open scoped ComplexConjugate

variable {n : ℕ}

/-- Clear the common denominator from the rational basis. -/
def polys : {n : ℕ} → (Fin n → ℂ) → Fin n → ℂ[X]
  | 0, _, i => Fin.elim0 i
  | n+1, a, i => Fin.cases (motive := fun _ => ℂ[X])
      (∏ j : Fin n, (1 - C (a j.succ) * X))
      (fun j => (X - C (conj (a 0))) * polys (Fin.tail a) j) i

theorem polys_zero (a : Fin (n+1) → ℂ) :
    polys a 0 = ∏ j : Fin n, (1 - C (a j.succ) * X) := by rw [polys, Fin.cases_zero]

theorem polys_succ (a : Fin (n+1) → ℂ) (j : Fin n) :
    polys a j.succ = (X - C (conj (a 0))) * polys (Fin.tail a) j := by
  rw [polys, Fin.cases_succ]

private theorem degree_bound (a : Fin n → ℂ) (i : Fin n) : (polys a i).natDegree < n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      rw [polys_zero]
      apply Nat.lt_succ_of_le
      refine (natDegree_prod_le _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ => 1) (fun j _ => ?_)).trans (by simp)
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      refine (natDegree_C_mul_le _ _).trans (by simp)
    | succ j =>
      rw [polys_succ]
      refine natDegree_mul_le.trans_lt ?_
      rw [natDegree_X_sub_C, add_comm]
      exact Nat.succ_lt_succ (ih _ j)

/-- The constant determinant factor from the numerator basis. -/
def factor (a : Fin n → ℂ) :=
  (Matrix.of fun (i j : Fin n) => (polys a j).coeff i).det

theorem polys_det (a v : Fin n → ℂ) :
    (Matrix.of (fun i j => (polys a j).eval (v i))).det = (vandermonde v).det * factor a := by
  rw [factor, ← det_mul]
  congr 1
  ext i j
  rw [of_apply, eval_eq_sum_range' (degree_bound a j), ← Fin.sum_univ_eq_sum_range,
    Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [of_apply, vandermonde_apply, mul_comm]

private theorem vander_succ (v : Fin (n+1) → ℂ) :
    (vandermonde v).det = (∏ j : Fin n, (v j.succ - v 0)) * (vandermonde (Fin.tail v)).det := by
  have h {m : ℕ} (w : Fin m → ℂ) (i : Fin m) :
      (∏ j ∈ Finset.Ioi i, (w j - w i)) = ∏ j, if i < j then w j - w i else 1 := by
    rw [show Finset.Ioi i = Finset.univ.filter (i < ·) by ext; simp, Finset.prod_filter]
  rw [det_vandermonde, Fin.prod_univ_succ, det_vandermonde]
  simp_rw [h]
  simp only [Fin.prod_univ_succ, lt_self_iff_false, ite_false, Fin.succ_pos, ite_true,
    Fin.not_lt_zero, one_mul, Fin.succ_lt_succ_iff, Fin.tail]


private theorem eval_succ (a v : Fin (n+1) → ℂ) (h : v 0 = conj (a 0)) :
    (Matrix.of (fun i j => (polys a j).eval (v i))).det =
      (∏ j : Fin n, (1 - a j.succ * v 0)) *
        ((∏ i : Fin n, (v i.succ - v 0)) *
          (Matrix.of (fun i j => (polys (Fin.tail a) j).eval (Fin.tail v i))).det) := by
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · simp only [Fin.val_zero, pow_zero, one_mul, Matrix.of_apply, polys_zero, Polynomial.eval_prod,
      eval_sub, eval_one, eval_mul, eval_C, eval_X, Fin.succAbove_zero]
    congr 1
    rw [← Matrix.det_mul_column]
    apply congrArg Matrix.det
    ext i j
    rw [submatrix_apply, of_apply, polys_succ, eval_mul, eval_sub, eval_X, eval_C, ← h]
    rfl
  · intro j _ hj
    cases j using Fin.cases with
    | zero => contradiction
    | succ j => simp [polys_succ, h]

theorem factor_succ (a : Fin (n+1) → ℂ) :
    factor a = (∏ j : Fin n, (1 - a j.succ * conj (a 0))) * factor (Fin.tail a) := by
  let v : Fin (n+1) → ℂ := fun i => conj (a 0) + (i.val : ℂ)
  have h : v 0 = conj (a 0) := by simp [v]
  have hinj : Function.Injective v := by
    intro i j hij
    exact Fin.ext (Nat.cast_injective (R := ℂ) (add_left_cancel hij))
  apply mul_left_cancel₀ (det_vandermonde_ne_zero_iff.mpr hinj)
  rw [← polys_det, eval_succ a v h, polys_det, vander_succ v, h]
  ring

end Thermal.Rational
