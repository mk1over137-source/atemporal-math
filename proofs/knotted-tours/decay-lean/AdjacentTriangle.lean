/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import TrigapFactor
import Mathlib.Algebra.BigOperators.Fin

/-! # Iterating a diagonal contraction in an upper triangular array -/

namespace Adjacency
open Finset Trigap
open scoped BigOperators

private theorem expect_snoc {r : ℕ} (f : Bits (Fin (r + 1)) → ℝ) :
    (𝔼 u, f u) = 𝔼 v : Bits (Fin r), 𝔼 b : Bool × Bool, f (Fin.snoc v b) := by
  rw [expect_comm, ← expect_product', univ_product_univ]
  symm
  exact Fintype.expect_equiv (Fin.snocEquiv fun _ => Bool × Bool) _ _ fun _ => rfl

/-- Integrate the last bit pair. It affects only the final column, where
the previous pairs contribute a fixed translation. -/
private theorem last_bound {r : ℕ} (a : Fin (r+1) → Fin (r+1) → ℝ)
    (hu : ∀ j : Fin r, a (Fin.last r) j.castSucc = 0) (t R : ℝ)
    (h : ∀ x, (𝔼 b : Bool × Bool,
      factor (x + t * a (Fin.last r) (Fin.last r) * diff b)) ≤ R)
    (v : Bits (Fin r)) :
    (𝔼 b : Bool × Bool, ∏ j,
      factor (t * ∑ i, a i j * diff (Fin.snoc (α := fun _ => Bool × Bool) v b i))) ≤
      (∏ j : Fin r, factor (t * ∑ i : Fin r, a i.castSucc j.castSucc * diff (v i))) * R := by
  simp only [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    hu, mul_zero, zero_mul, add_zero, mul_add, ← mul_assoc, ← mul_expect]
  exact mul_le_mul_of_nonneg_left (h _) (prod_nonneg fun _ _ => factor_nonneg _)

/-- A common one-coordinate contraction, uniform over translations, gives
a factor of R for each diagonal entry. -/
theorem triangle {r : ℕ} (a : Fin r → Fin r → ℝ) (hu : ∀ i j, j < i → a i j = 0)
    (t R : ℝ) (hr : 0 ≤ R)
    (h : ∀ i x, (𝔼 b : Bool × Bool, factor (x + t * a i i * diff b)) ≤ R) :
    (𝔼 u : Bits (Fin r), ∏ j, factor (t * ∑ i, a i j * diff (u i))) ≤ R ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    let a' : Fin r → Fin r → ℝ := fun i j => a i.castSucc j.castSucc
    have h' := ih a' (fun i j hij => hu _ _ (Fin.castSucc_lt_castSucc_iff.mpr hij))
      (fun i => h i.castSucc)
    rw [expect_snoc, pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h' hr)
    rw [expect_mul]
    exact expect_le_expect fun v _ =>
      last_bound a (fun j => hu _ _ j.castSucc_lt_last) t R (h _) v

end Adjacency
