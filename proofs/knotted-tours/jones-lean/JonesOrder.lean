/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this proof for the Hamiltonian knots manuscript.
-/
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Finite differencing in the characteristic function

Phases use radians. The selected signs in the paper correspond to vectors of
bits. A separate finite sample space records prior conditioning.
-/

open Finset ComplexConjugate
open scoped BigOperators
noncomputable section

namespace JonesOrder

/-- Complex exponential with phase in radians. -/
def wave (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

/-- Mixed difference, taking the first copy minus the second in every slot. -/
def cube {α : Type*} : {n : ℕ} → ((Fin n → α) → ℝ) → (Fin n → α × α) → ℝ
  | 0, f, _ => f Fin.elim0
  | _ + 1, f, p =>
    cube (fun x => f (Fin.cons (p 0).1 x) - f (Fin.cons (p 0).2 x)) (Fin.tail p)

private lemma avg_pair {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℂ) :
    (𝔼 p, f p) = 𝔼 x, 𝔼 y, f (x, y) := by
  rw [← univ_product_univ, expect_product]

private lemma avg_cons {α : Type*} [Fintype α] {d : ℕ} (f : (Fin (d + 1) → α) → ℂ) :
    (𝔼 p, f p) = 𝔼 x, 𝔼 y, f (Fin.cons x y) := by
  let e := Fin.consEquiv (n := d) (fun _ => α)
  exact (Fintype.expect_equiv e (fun p => f (e p)) f (fun _ => rfl)).symm.trans
    (avg_pair (fun p => f (e p)))

private lemma avg_real {α : Type*} [Fintype α] (f : α → ℝ) :
    ((𝔼 x, f x : ℝ) : ℂ) = 𝔼 x, (f x : ℂ) := by
  simp [Fintype.expect_eq_sum_div_card]

private lemma avg_sq {α : Type*} [Fintype α] (f : α → ℂ) :
    ‖𝔼 x, f x‖ ^ 2 ≤ 𝔼 x, ‖f x‖ ^ 2 := by
  cases isEmpty_or_nonempty α
  · simp
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (RCLike.norm_expect_le (K := ℂ)) 2) ?_
  simpa only [mul_one, one_pow, Fintype.expect_one] using
    expect_mul_sq_le_sq_mul_sq univ (fun x => ‖f x‖) (fun _ => (1 : ℝ))

private lemma avg_delta {α : Type*} [Fintype α] (f : α → ℝ) :
    ((‖𝔼 x, wave (f x)‖ ^ 2 : ℝ) : ℂ) = 𝔼 p : α × α, wave (f p.1 - f p.2) := by
  have hc : conj (𝔼 x, wave (f x)) = 𝔼 x, conj (wave (f x)) := by
    simp [Fintype.expect_eq_sum_div_card]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hc,
    Fintype.expect_mul_expect, avg_pair]
  simp only [wave, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    Complex.ofReal_sub, sub_mul, mul_neg, ← Complex.exp_add, ← sub_eq_add_neg]

private lemma cs {α β : Type*} [Fintype α] [Fintype β] (f : β → α → ℝ) :
    ∃ r : ℝ, ‖𝔼 b, 𝔼 x, wave (f b x)‖ ^ 2 ≤ r ∧
      (𝔼 b, 𝔼 p : α × α, wave (f b p.1 - f b p.2)) = (r : ℂ) := by
  refine ⟨_, avg_sq (fun b => 𝔼 x, wave (f b x)), ?_⟩
  simp_rw [← avg_delta, ← avg_real]

private lemma cs_head {α β : Type*} [Fintype α] [Fintype β] {n : ℕ}
    (f : β → (Fin (n + 1) → α) → ℝ) :
    ∃ r : ℝ, ‖𝔼 b, 𝔼 x, wave (f b x)‖ ^ 2 ≤ r ∧
      (𝔼 p : β × α × α, 𝔼 y : Fin n → α,
        wave (f p.1 (Fin.cons p.2.1 y) - f p.1 (Fin.cons p.2.2 y))) = (r : ℂ) := by
  have h := cs (fun z : β × (Fin n → α) => fun a => f z.1 (Fin.cons a z.2))
  rw [avg_pair, avg_pair] at h
  simp_rw [expect_comm (univ : Finset (Fin n → α))] at h
  rw [avg_pair]
  simp_rw [avg_cons (d := n) (α := α)]
  exact h

universe u

/-- Repeated Cauchy–Schwarz for independent finite uniform vectors, with
an extra uniform variable carrying previous copies. The mean on the right
is itself real and nonnegative. The phase may absorb any real frequency. -/
theorem decouple {α β : Type u} [Fintype α] [Fintype β] {n : ℕ}
    (hn : 0 < n) (f : β → (Fin n → α) → ℝ) :
    ∃ r : ℝ, ‖𝔼 b, 𝔼 x, wave (f b x)‖ ^ (2 ^ n) ≤ r ∧
      (𝔼 b, 𝔼 p, wave (cube (f b) p)) = (r : ℂ) := by
  induction n generalizing β with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ n ih =>
    rw [pow_succ', pow_mul]
    let g (p : β × α × α) (y : Fin n → α) :=
      f p.1 (Fin.cons p.2.1 y) - f p.1 (Fin.cons p.2.2 y)
    have heq : (𝔼 b, 𝔼 p, wave (cube (f b) p)) = 𝔼 p, 𝔼 y, wave (cube (g p) y) := by
      rw [avg_pair]
      simp_rw [avg_cons (d := n) (α := α × α)]
      simp only [g, cube, Fin.cons_zero, Fin.tail_cons]
    rw [heq]
    obtain ⟨r, hr, he⟩ := cs_head f
    rcases Nat.eq_zero_or_pos n with h | h
    · subst n
      refine ⟨r, by simpa using hr, ?_⟩
      have h0 : (default : Fin 0 → α) = Fin.elim0 := Subsingleton.elim _ _
      simpa [cube, g, Fintype.expect_eq_sum_div_card, h0] using he
    · obtain ⟨s, hs, hs'⟩ := ih h g
      refine ⟨s, ?_, hs'⟩
      have hp : 0 ≤ r := (sq_nonneg _).trans hr
      have he' : (𝔼 p, 𝔼 y, wave (g p y)) = (r : ℂ) := he
      rw [he', Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp] at hs
      exact (pow_le_pow_left₀ (sq_nonneg _) hr _).trans hs

/-- Signed difference of two fair bits, embedded through the integers. -/
def bitDiff (x : ZMod 2 × ZMod 2) : ℝ := ((x.1.val : ℤ) - (x.2.val : ℤ) : ℤ)

/-- Mean cosine for a product of `d` independent bit differences, `d > 0`. -/
def factor (d : ℕ) (t : ℝ) : ℝ := 1 - (1 / 2) ^ d * (1 - Real.cos t)

private lemma avg_bit (g : ZMod 2 → ℂ) :
    (𝔼 x, g x) = (g 0 + g 1) / 2 := by
  have h : (∑ x, g x) = g 0 + g 1 := Fin.sum_univ_two (fun x => g x)
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, h]
  norm_num

private lemma avg_step (d : ℕ) (t : ℝ) :
    (𝔼 x : Fin (d + 1) → ZMod 2 × ZMod 2, wave (t * ∏ j, bitDiff (x j))) =
       (2 + (𝔼 x : Fin d → ZMod 2 × ZMod 2, wave (t * ∏ j, bitDiff (x j))) +
        (𝔼 x : Fin d → ZMod 2 × ZMod 2, wave (-t * ∏ j, bitDiff (x j)))) / 4 := by
  have h : wave 0 = 1 := by simp [wave]
  rw [avg_cons, avg_pair]
  simp only [avg_bit, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← mul_assoc,
    bitDiff, ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one, Int.cast_zero,
    Int.cast_one, Int.cast_sub, sub_zero, sub_self, zero_sub, mul_zero, zero_mul,
    mul_one, mul_neg, h, Fintype.expect_const]
  ring

/-- Exact characteristic function of a product of independent bit differences. -/
theorem lazy_product (d : ℕ) (hd : 0 < d) (t : ℝ) :
    (𝔼 x : Fin d → ZMod 2 × ZMod 2, wave (t * ∏ j, bitDiff (x j))) =
      (factor d t : ℂ) := by
  induction d, hd using Nat.le_induction generalizing t with
  | base =>
    rw [avg_step]
    simp [factor, wave, Complex.cos]
    ring
  | succ d hd ih =>
    rw [avg_step, ih, ih]
    simp [factor, pow_succ]
    ring

/-- Every row contributes a nonnegative factor. -/
theorem factor_nonneg {d : ℕ} (hd : 0 < d) (t : ℝ) :
    0 ≤ factor d t := by
  have hp : (1 / 2 : ℝ) ^ d ≤ 1 / 2 := by
    simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hd
  unfold factor
  refine sub_nonneg.mpr ?_
  have hc : 1 - Real.cos t ≤ 2 := by linarith [Real.neg_one_le_cos t]
  exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans (by linarith)

private lemma avg_prod {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (g : ι → α → ℂ) :
    (𝔼 x : ι → α, ∏ i, g i (x i)) = ∏ i, 𝔼 a, g i a := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Nat.cast_pow, prod_div_distrib,
    prod_const, card_univ, Fintype.prod_sum]

/-- Transpose the independent copies to group by row and evaluate each row. -/
theorem row_mean {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (hd : 0 < d) (Y : ι → ℝ) :
    (𝔼 p : Fin d → (ι → ZMod 2) × (ι → ZMod 2),
      wave (∑ i, Y i * ∏ j : Fin d, bitDiff ((p j).1 i, (p j).2 i))) =
      ((∏ i, factor d (Y i) : ℝ) : ℂ) := by
  let e := (Equiv.piCongrRight (fun _ : Fin d =>
      (Equiv.arrowProdEquivProdArrow ι (fun _ => ZMod 2) (fun _ => ZMod 2)).symm)).trans
    (Equiv.piComm (fun _ : Fin d => fun _ : ι => ZMod 2 × ZMod 2))
  refine (Fintype.expect_equiv e _ (fun x =>
    ∏ i, wave (Y i * ∏ j, bitDiff (x i j))) ?_).trans ?_
  · intro p
    simp only [wave, Complex.ofReal_sum, sum_mul, Complex.exp_sum]
    rfl
  · rw [avg_prod (fun i (x : Fin d → ZMod 2 × ZMod 2) => wave (Y i * ∏ j, bitDiff (x j)))]
    simp only [lazy_product d hd, Complex.ofReal_prod]

/-- Conditional characteristic function bound for the Jones phase.
The input is exactly the mixed-difference formula, with the final role
placed first and its frequency included in `Y`, in radians. -/
theorem decouple_product {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (hd : 0 < d) (f : (Fin (d + 1) → ι → ZMod 2) → ℝ)
    (Y : ((ι → ZMod 2) × (ι → ZMod 2)) → ι → ℝ)
    (hc : ∀ u p, cube f (Fin.cons u p) =
       ∑ i, Y u i * ∏ j : Fin d, bitDiff ((p j).1 i, (p j).2 i)) :
    ‖𝔼 x, wave (f x)‖ ^ (2 ^ (d + 1)) ≤ 𝔼 u, ∏ i, factor d (Y u i) := by
  obtain ⟨r, hr, he⟩ := decouple (Nat.succ_pos d) (fun _ : PUnit.{u + 1} => f)
  simp only [Fintype.expect_const] at hr he
  rw [avg_cons] at he
  simp_rw [hc, row_mean hd, ← avg_real] at he
  rwa [Complex.ofReal_injective he]

end JonesOrder
