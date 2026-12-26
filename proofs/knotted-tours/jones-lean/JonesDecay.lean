/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this proof for the Hamiltonian knots manuscript.
-/
import JonesOrder
import JonesDyadic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Fourier decay from residues of a vector of differences

Bounds on sparse residues control products of conditional characteristic functions.
-/

open Finset Matrix
open scoped Real BigOperators

noncomputable section

namespace JonesBounds

/-- A short, nonzero multiplier cannot erase a detectable coordinate. -/
theorem short_ne {a y : ℤ} {k h : ℕ} (ha : a ≠ 0) (hs : |a| < 2 ^ k)
    (hy : ¬ (2 : ℤ) ^ h ∣ y) : ¬ (2 : ℤ) ^ (h + k) ∣ a * y := by
  induction k generalizing a with
  | zero => exact absurd (Int.one_le_abs ha) (not_le_of_gt (by simpa using hs))
  | succ k ih =>
    intro hd
    by_cases he : (2 : ℤ) ∣ a
    · obtain ⟨a, rfl⟩ := he
      rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2), pow_succ'] at hs
      rw [← Nat.add_assoc, Nat.add_one, pow_succ', mul_assoc] at hd
      apply ih (a := a) (by intro h; simp [h] at ha) (by omega)
      obtain ⟨c, hc⟩ := hd
      exact ⟨c, mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) (hc.trans (mul_assoc _ _ _))⟩
    · exact hy ((pow_dvd_pow (2 : ℤ) (Nat.le_add_right h (k + 1))).trans
        (Int.prime_two.pow_dvd_of_dvd_mul_left _ he hd))

/-- Uniform gap at every nontrivial integer frequency. -/
theorem cos_gap {z : ℤ} {q : ℕ} (hz : ¬ (q : ℤ) ∣ z) :
    8 / (q : ℝ) ^ 2 ≤ 1 - Real.cos (2 * π / q * z) := by
  by_cases hq : q = 0
  · simp [hq]
  have hq0 := Nat.pos_of_ne_zero hq
  let t : ℝ := z / (q : ℝ)
  let j := round t
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq0
  have hin : 1 ≤ |(z : ℝ) - q * (j : ℝ)| := by
    have h : z - (q : ℤ) * j ≠ 0 := sub_ne_zero.mpr fun he => hz ⟨j, he⟩
    exact_mod_cast Int.one_le_abs h
  have hlo : 1 / (q : ℝ) ≤ |t - j| := by
    change _ ≤ |(z : ℝ) / q - j|
    rw [div_sub' hq'.ne', abs_div, abs_of_pos hq']
    exact div_le_div_of_nonneg_right (by simpa [mul_comm] using hin) hq'.le
  have hhi : |π * (t - j)| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_one_div]
    exact mul_le_mul_of_nonneg_left (abs_sub_round t) Real.pi_pos.le
  have hj := Real.mul_abs_le_abs_sin hhi
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at hj
  have hs : 2 / (q : ℝ) ≤ |Real.sin (π * (t - j))| := by
    rw [div_eq_mul_one_div]
    exact (mul_le_mul_of_nonneg_left hlo (by norm_num : (0 : ℝ) ≤ 2)).trans hj
  have hsq := pow_le_pow_left₀ (by positivity) hs 2
  rw [sq_abs, div_pow] at hsq
  rw [← Real.cos_sub_int_mul_two_pi _ j,
    show 2 * π / q * z - (j : ℝ) * (2 * π) = 2 * (π * (t - j)) by unfold t; ring,
    Real.cos_two_mul_eq_one_sub]
  rw [div_eq_mul_inv] at hsq ⊢
  linarith

open JonesOrder

/-- An average bounded by one everywhere and by c off an exceptional set. -/
theorem except_le {Ω : Type*} [Fintype Ω] (f : Ω → ℝ)
    (bad : Ω → Prop) [DecidablePred bad] {c : ℝ} (hc : 0 ≤ c)
    (hle : ∀ x, f x ≤ 1) (hg : ∀ x, ¬ bad x → f x ≤ c) :
    𝔼 x, f x ≤ (#{x | bad x} : ℝ) / Fintype.card Ω + c := by
  rcases isEmpty_or_nonempty Ω with h | h
  · simpa using hc
  calc
    _ ≤ 𝔼 x, ((if bad x then (1 : ℝ) else 0) + c) := by
      apply expect_le_expect
      intro x _
      split
      · exact (hle x).trans (le_add_of_nonneg_right hc)
      · simpa using hg x ‹¬ bad x›
    _ = _ := by
      rw [expect_eq_sum_div_card, sum_add_distrib, sum_boole, sum_const,
        nsmul_eq_mul, add_div, card_univ, mul_div_cancel_left₀ _ (by positivity)]

/-- The contribution when more than s residues are visible. -/
theorem many_le {ι : Type*} [Fintype ι] {d h k s : ℕ} (hd : 0 < d)
    {a : ℤ} (ha : a ≠ 0) (hs : |a| < 2 ^ k) (y : ι → ℤ)
    (hy : s < #{i | ¬ (2 : ℤ) ^ h ∣ y i}) :
    ∏ i, factor d (2 * π / (2 ^ (h + k) : ℕ) * ↑(a * y i)) ≤
      Real.exp (-(s : ℝ) * (1 / 2) ^ d * (8 / (2 ^ (h + k) : ℕ) ^ 2)) := by
  let S := univ.filter (fun i => ¬ (2 : ℤ) ^ h ∣ y i)
  let q := 2 ^ (h + k)
  let t (i : ι) : ℝ := 2 * π / (q : ℕ) * ↑(a * y i)
  let r : ℝ := (1 / 2) ^ d * (8 / (q : ℕ) ^ 2)
  change ∏ i, factor d (t i) ≤ _
  calc
    _ ≤ ∏ i ∈ S, factor d (t i) := by
      apply prod_le_prod_of_subset_of_le_one₀ (subset_univ S)
        (fun i _ => factor_nonneg hd _)
      exact fun i _ _ => sub_le_self _ (mul_nonneg (by positivity)
        (sub_nonneg.mpr (Real.cos_le_one _)))
    _ ≤ ∏ _i ∈ S, Real.exp (-r) := by
      apply prod_le_prod₀ (fun i _ => factor_nonneg hd _)
      intro i hi
      apply le_trans _ (Real.add_one_le_exp (-r))
      rw [neg_add_eq_sub]
      apply sub_le_sub_left
      refine mul_le_mul_of_nonneg_left (cos_gap ?_) (by positivity)
      have hz := short_ne ha hs (mem_filter.mp hi).2
      simpa [q] using hz
    _ ≤ _ := by
      rw [prod_const, ← Real.exp_natCast_mul, Real.exp_le_exp]
      change _ ≤ -(s : ℝ) * (1 / 2) ^ d * (8 / (q : ℕ) ^ 2)
      rw [mul_neg, mul_assoc (-(s : ℝ)), neg_mul, neg_le_neg_iff]
      have hle : (s : ℝ) ≤ S.card := by exact_mod_cast hy.le
      exact mul_le_mul_of_nonneg_right hle (by positivity)

/-- The angle contributed by each row after taking the mixed difference. -/
def angle {ι : Type*} [Fintype ι] (C : Matrix ι ι ℤ) (a : ℤ) (q : ℕ)
    (u : (ι → ZMod 2) × (ι → ZMod 2)) (i : ι) : ℝ :=
  2 * π / q * ↑(a * (C *ᵥ ((fun j => ((u.1 j).val : ℤ)) - fun j => ((u.2 j).val : ℤ))) i)

/-- Explicit sparse count divided by the size of the binary cube, plus the
decay on the remaining vectors. This is before taking the repeated roots. -/
def cost (R m s d q : ℕ) : ℝ :=
  (((1 + R * 2 ^ (24 * m + 1)) ^ s * 2 ^ (R / 4) : ℕ) : ℝ) / (2 : ℝ) ^ R +
  Real.exp (-(s : ℝ) * (1 / 2) ^ d * (8 / (q : ℝ) ^ 2))

/-- Average first in the left copy of the bits, holding the right copy fixed. -/
theorem angle_le {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℤ)
    {m d k : ℕ} (s : ℕ) (hd : 0 < d) (hdet : ¬ (2 : ℤ) ^ (6 * m * Fintype.card ι + 1) ∣ C.det)
    {a : ℤ} (ha : a ≠ 0) (hs : |a| < 2 ^ k) (b : ι → ZMod 2) :
    𝔼 x, ∏ i, factor d (angle C a (2 ^ (24 * m + 1 + k)) (x, b) i) ≤
      cost (Fintype.card ι) m s d (2 ^ (24 * m + 1 + k)) := by
  let q := 2 ^ (24 * m + 1 + k)
  let y := fun x : ι → ZMod 2 =>
    C *ᵥ ((fun j => ((x j).val : ℤ)) - fun j => ((b j).val : ℤ))
  let bad := fun x => #{i | ¬ (2 : ℤ) ^ (24 * m + 1) ∣ y x i} ≤ s
  let f := fun x => ∏ i, factor d (angle C a q (x, b) i)
  have hu (x) : f x ≤ 1 := by
    apply prod_le_one₀ (fun i _ => factor_nonneg hd _)
    exact fun i _ => sub_le_self _ (mul_nonneg (by positivity)
      (sub_nonneg.mpr (Real.cos_le_one _)))
  have hg (x) (hx : ¬ bad x) : f x ≤ Real.exp (-(s : ℝ) * (1 / 2) ^ d * (8 / (q : ℝ) ^ 2)) :=
    many_le (h := 24 * m + 1) hd ha hs (y x) (lt_of_not_ge hx)
  refine (except_le f bad (by positivity) hu hg).trans (add_le_add_left ?_ _)
  have hc : (Fintype.card (ι → ZMod 2) : ℝ) = (2 : ℝ) ^ Fintype.card ι := by
    simp [ZMod.card]
  rw [hc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast JonesDyadic.sparse_bound C m s hdet (fun j => ((b j).val : ℤ))

/-- The conditional character estimate for one successful selection. -/
theorem conditional_le {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℤ)
    {m d k : ℕ} (s : ℕ) (hd : 0 < d) (hdet : ¬ (2 : ℤ) ^ (6 * m * Fintype.card ι + 1) ∣ C.det)
    {a : ℤ} (ha : a ≠ 0) (hs : |a| < 2 ^ k)
    (f : (Fin (d + 1) → ι → ZMod 2) → ℝ)
    (hc : ∀ u p, cube f (Fin.cons u p) =
       ∑ i, angle C a (2 ^ (24 * m + 1 + k)) u i *
         ∏ j : Fin d, bitDiff ((p j).1 i, (p j).2 i)) :
    ‖𝔼 x, wave (f x)‖ ^ (2 ^ (d + 1)) ≤
      cost (Fintype.card ι) m s d (2 ^ (24 * m + 1 + k)) := by
  refine (decouple_product hd f _ hc).trans ?_
  rw [← univ_product_univ, expect_product, expect_comm]
  exact (expect_le_expect (fun b _ => angle_le C s hd hdet ha hs b)).trans_eq
    (expect_const univ_nonempty _)

end JonesBounds
