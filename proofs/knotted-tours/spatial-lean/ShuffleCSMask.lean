/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import ShuffleCSTable
import Trigap

/-! # Characteristic function with two independent ordering bits

Each order difference is nonzero with probability one half. On the
event that both are nonzero, the trilinear expectation is real and has
the same value for the two possible signs. -/

namespace ShuffleCS
open Convexity Finset ComplexConjugate Trigap
open scoped BigOperators
noncomputable section

private theorem phase_neg (u : ℝ) : phase (-u) = conj (phase u) := by
  simp only [phase,←Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,
    mul_neg,Complex.ofReal_neg,neg_mul]

private theorem bit_mask (u : ℝ) :
    (𝔼 s : Bool × Bool, 𝔼 t : Bool × Bool, phase (diff s * diff t * u)) =
      (6 + phase u + conj (phase u)) / 8 := by
  have h : phase 0 = 1 := by simp [phase]
  simp only [Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type,
    Fintype.sum_bool,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,
    diff,ite_true,ite_false,Bool.false_eq_true,sub_self,sub_zero,zero_sub,zero_mul,mul_zero,
    mul_one,one_mul,neg_mul,mul_neg,h,phase_neg,map_one,starRingEnd_self_apply]
  ring

private theorem conj_mean {α : Type*} [Fintype α] (u : α → ℂ) :
    (𝔼 i, conj (u i)) = conj (𝔼 i, u i) := by
  simp only [Fintype.expect_eq_sum_div_card,map_sum,map_div₀,map_natCast]

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- One group's mean after averaging the two ordering vectors. The tensor
already includes the frequency and the common final-role differences. -/
def masked (t : A → B → C → ℝ) : ℝ := (3 + (expectation t).re) / 4

theorem masked_eq (t : A → B → C → ℝ) :
    (𝔼 x, 𝔼 y, 𝔼 z, 𝔼 s : Bool × Bool, 𝔼 r : Bool × Bool,
      phase (diff s * diff r * form t x y z)) = (masked t : ℂ) := by
  simp only [bit_mask,←expect_div,expect_add_distrib,Fintype.expect_const,conj_mean]
  have h := Complex.re_add_im (expectation t)
  rw [expectation_real,Complex.ofReal_zero,zero_mul,add_zero] at h
  change (6 + expectation t + conj (expectation t)) / 8 = _
  rw [Complex.conj_eq_iff_im.mpr (expectation_real t)]
  unfold masked
  rw [Complex.ofReal_div,Complex.ofReal_add,h]
  push_cast
  ring

theorem masked_nonneg (t : A → B → C → ℝ) : 0 ≤ masked t := by
  unfold masked
  linarith only [expectation_nonneg t]

theorem masked_gap (t : A → B → C → ℝ) :
    masked t ≤ 1 - min 1 (4 * mass t) / 4608 := by
  unfold masked
  linarith only [trigap_explicit t]

end
end ShuffleCS
