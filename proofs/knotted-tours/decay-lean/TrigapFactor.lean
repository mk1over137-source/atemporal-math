/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.Round
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Characteristic functions of independent differences of fair bits

The product measure is the uniform average over the full function space.
Every coordinate consists of two independent bits. -/

namespace Trigap
open Real Finset
open scoped BigOperators
noncomputable section

/-- Independent realizations of the two copies of each bit. -/
abbrev Bits (ι : Type*) := ι → Bool × Bool

/-- Difference of two independent fair bits. -/
def diff (x : Bool × Bool) : ℝ := (if x.1 then 1 else 0) - (if x.2 then 1 else 0)

/-- Unit-period complex exponential. -/
def phase (x : ℝ) : ℂ := Complex.exp ((2 * π * x : ℝ) * Complex.I)

/-- The characteristic function of a single difference variable. -/
def factor (x : ℝ) : ℝ := cos (π*x)^2

theorem factor_nonneg (x : ℝ) : 0 ≤ factor x := sq_nonneg _

theorem factor_le (x : ℝ) : factor x ≤ 1 := by
  unfold factor
  linarith [sin_sq_add_cos_sq (π*x), sq_nonneg (sin (π*x))]

theorem phase_diff (x : ℝ) : (𝔼 b : Bool × Bool, phase (x * diff b)) = (factor x : ℂ) := by
  have he : factor x = (1 + cos (2 * π * x))/2 := by
    rw [mul_assoc,cos_two_mul]
    unfold factor
    ring
  rw [he,expect_eq_sum_div_card,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,diff,phase,ite_true,ite_false,Bool.false_eq_true,
    sub_self,zero_sub,sub_zero,mul_zero,mul_one,mul_neg,Complex.ofReal_neg,Complex.ofReal_one,
    Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_cos,Complex.cos,
    Complex.ofReal_zero,zero_mul,Complex.exp_zero,card_univ,Fintype.card_prod,Fintype.card_bool,
    Nat.cast_mul,Nat.cast_ofNat]
  ring

variable {ι : Type*} [Fintype ι]

/-- Real linear form in independent difference variables. -/
def lin (t : ι → ℝ) (x : Bits ι) : ℝ := ∑ i, t i * diff (x i)

/-- Squared-cosine product obtained on averaging out a group. -/
def product (t : ι → ℝ) : ℝ := ∏ i, factor (t i)

private theorem phase_sum (f : ι → ℝ) :
    phase (∑ i, f i) = ∏ i, phase (f i) := by
  simp only [phase,mul_sum,Complex.ofReal_sum,sum_mul,Complex.exp_sum]

theorem phase_lin [DecidableEq ι] (t : ι → ℝ) : (𝔼 x, phase (lin t x)) = (product t : ℂ) := by
  simp only [lin,phase_sum,product,Complex.ofReal_prod,← phase_diff]
  simp only [expect_eq_sum_div_card,prod_div_distrib,prod_const,card_univ]
  rw [Fintype.prod_sum (κ := fun _ => Bool × Bool) (fun i b => phase (t i * diff b))]
  simp [Bits]

theorem cosine_lin [DecidableEq ι] (t : ι → ℝ) :
    (𝔼 x, cos (2 * π * lin t x)) = product t := by
  have h := congrArg Complex.re (phase_lin t)
  simpa only [Complex.re_expect,phase,Complex.exp_ofReal_mul_I_re,Complex.ofReal_re] using h

theorem product_nonneg (t : ι → ℝ) : 0 ≤ product t :=
  prod_nonneg fun _ _ => factor_nonneg _

theorem product_le (t : ι → ℝ) : product t ≤ 1 :=
  prod_le_one₀ (fun _ _ => factor_nonneg _) (fun _ _ => factor_le _)

/-- Deleting coordinates cannot decrease the conditional expectation. -/
theorem delete (t : ι → ℝ) (s : Finset ι) : product t ≤ ∏ i ∈ s, factor (t i) :=
  prod_le_prod_of_subset_of_le_one₀ (subset_univ s)
    (fun _ _ => factor_nonneg _) (fun _ _ _ => factor_le _)

end
end Trigap
