/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.AngularAdjoint

@[expose] public section

/-!
# The two angular actions in the circular Morris recurrence

A mark is a factor 1 − Xᵢ. When the angular operator acts on a newly
marked coordinate, the exchange terms with other marked coordinates
vanish. Every remaining exchange removes the new mark with coefficient −1.
-/

open Finset MvPolynomial Thermal.Polynomial

noncomputable section

namespace Thermal.Stability.Rate.Leading.Morris

variable {n : ℕ}

/-- Product of the factors indexed by a chosen set. -/
def marks (s : Finset (Fin n)) : MvPolynomial (Fin n) ℂ :=
  ∏ j ∈ s, (1 - X j)

/-- An equal power of each marked factor. -/
def full (n a : ℕ) : MvPolynomial (Fin n) ℂ := marks univ ^ a

theorem marks_insert {i : Fin n} {s : Finset (Fin n)} (hi : i ∉ s) :
    marks (insert i s) = (1 - X i) * marks s := prod_insert hi

private theorem marks_swap {i j : Fin n} {s : Finset (Fin n)} (h : i ∈ s ↔ j ∈ s) :
    rename (Equiv.swap i j) (marks s) = marks s := by
  rw [marks, map_prod]
  refine prod_equiv (Equiv.swap i j) ?_ (fun x _ => by simp)
  intro x
  by_cases hi : x = i
  · simpa only [hi, Equiv.swap_apply_left] using h
  by_cases hj : x = j
  · simpa only [hj, Equiv.swap_apply_right] using h.symm
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]

private theorem full_swap (i j : Fin n) (a : ℕ) :
    rename (Equiv.swap i j) (full n a) = full n a := by
  rw [full, map_pow, marks_swap (by simp : i ∈ univ ↔ j ∈ univ)]

private theorem marks_deriv {i : Fin n} {s : Finset (Fin n)} (hi : i ∉ s) :
    pderiv i (marks s) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp [marks]
  | @insert j s hj ih =>
    rw [mem_insert, not_or] at hi
    rw [marks_insert hj, pderiv_mul, ih hi.2, map_sub, pderiv_X]
    simp [Ne.symm hi.1]

private theorem full_deriv (i : Fin n) (a : ℕ) :
    (1 - X i) * pderiv i (full n a) = -(a : MvPolynomial (Fin n) ℂ) * full n a := by
  have h : (1 - X i) * marks (univ.erase i) = marks univ := by
    rw [← marks_insert (notMem_erase i univ), insert_erase (mem_univ i)]
  have hd : pderiv i (marks univ) = -marks (univ.erase i) := by
    rw [← h, pderiv_mul, marks_deriv (notMem_erase _ _), map_sub]
    simp
  cases a with
  | zero => simp [full]
  | succ a =>
    rw [full, pderiv_pow, hd, Nat.succ_sub_one, pow_succ]
    conv_rhs => rhs; rhs; rw [← h]
    ring

/-- Clearing the one new mark before pairing avoids any division at the pole. -/
theorem angular_full (i : Fin n) (b : ℕ) (γ : ℂ) :
    (1 - X i) * angular γ i (full n b) = -(b : MvPolynomial (Fin n) ℂ) * X i * full n b := by
  rw [angular_invariant γ i (fun j => full_swap i j b), mul_left_comm, full_deriv]
  ring

private theorem exchange_mark {i j : Fin n} {s : Finset (Fin n)} (hi : i ∉ s)
    (hij : i ≠ j) (a : ℕ) :
    swapQuot i j (marks (insert i s) * full n a) =
      if j ∉ s then -(marks s * full n a) else 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr (X_injective.ne hij))
  rw [swapQuot_spec, map_mul, full_swap]
  by_cases hj : j ∈ s
  · rw [ite_eq_right (not_not.mpr hj), marks_swap (by simp [hj] : i ∈ insert i s ↔ j ∈ insert i s)]
    ring
  · rw [ite_eq_left hj, marks_insert hi, map_mul, map_sub, map_one, rename_X, Equiv.swap_apply_left,
      marks_swap (by simp [hi, hj] : i ∈ s ↔ j ∈ s)]
    ring

private theorem exchanges {i : Fin n} {s : Finset (Fin n)} (hi : i ∉ s) (a : ℕ) :
    (∑ j ∈ univ.erase i, swapQuot i j (marks (insert i s) * full n a)) =
      -((n - (insert i s).card : ℕ) : MvPolynomial (Fin n) ℂ) * (marks s * full n a) := by
  have hs : (univ.erase i).filter (· ∉ s) = univ \ insert i s := by
    ext j
    simp
  rw [sum_congr rfl (fun j hj => exchange_mark hi (ne_of_mem_erase hj).symm a),
    ← sum_filter, hs, sum_const, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- The action on a newly marked coordinate counts only the unmarked coordinates. -/
theorem angular_mark {i : Fin n} {s : Finset (Fin n)} (hi : i ∉ s) (a : ℕ) (γ : ℂ) :
    angular γ i (marks (insert i s) * full n a) =
      -(a + 1 + γ * (n - (insert i s).card : ℕ) : ℂ) • (X i * (marks s * full n a)) := by
  have hd : pderiv i (marks (insert i s) * full n a) =
      -(a + 1 : MvPolynomial (Fin n) ℂ) * (marks s * full n a) := by
    rw [marks_insert hi, pderiv_mul, pderiv_mul, marks_deriv hi, map_sub, pderiv_X_self]
    rw [mul_right_comm (1 - X i) (marks s), full_deriv]
    simp only [Derivation.map_one_eq_zero]
    ring
  rw [angular_apply, hd, exchanges hi, smul_eq_C_mul, smul_eq_C_mul]
  simp only [map_neg, map_add, map_mul, map_natCast, map_one]
  ring

end Thermal.Stability.Rate.Leading.Morris
