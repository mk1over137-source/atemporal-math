/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import DyadicPackLemma
import MinorLists

/-! # The sampled exchange matrix is a minor of the row-by-column tensor -/

namespace DyadicBridge

open Equiv Finset EightTrials ExchangeMinor DyadicPack
open scoped BigOperators
noncomputable section

/-- One ordered triple of distinct block indices. -/
abbrev Row (N : ℕ) := Fin 3 ↪ Fin (3*N)

variable {N n r : ℕ}

/-- The law inside the conditional sampling frequency. -/
def rows (N : ℕ) (hN : 0 < N) : Law (Row N) where
  mass _ := 1 / Fintype.card (Row N)
  nonnegative _ := by positivity
  total := by
    have : Nonempty (Row N) := ⟨Fin.castLEEmb (by omega)⟩
    rw [sum_const,card_univ,nsmul_eq_mul,one_div, mul_inv_cancel₀]
    exact_mod_cast Fintype.card_ne_zero

theorem rows_avg (hN : 0 < N) (f : Row N → ℝ) :
    (rows N hN).avg f = 𝔼 z, f z := by
  simp only [Law.avg,rows,← mul_sum,expect_eq_sum_div_card,card_univ]
  ring

private theorem rows_iid (hN : 0 < N) (f : (Fin r → Row N) → ℝ) :
    ((rows N hN).iid r).avg f = 𝔼 z, f z := by
  simp only [Law.avg,Law.iid,rows,prod_const,card_univ,Fintype.card_fin,← mul_sum,
    expect_eq_sum_div_card,Fintype.card_fun,Nat.cast_pow,one_div,inv_pow]
  ring

variable (B : Cross (Fin n)) (x : Perm (Fin n))

/-- The integral tensor, before contracting with the final bit differences. -/
def entries (z : Row (n/16)) (j : Fin (n/16)) : ℤ :=
  let u := fun i => x ∘ uSlot n (z i)
  let v := x ∘ vSlot n j
  2 * (swapLink B (u 0) (u 2) * swapLink B (u 1) v -
    swapLink B (u 1) (u 2) * swapLink B (u 0) v)

theorem sampled (s : Fin r → Row (n/16)) (b : Fin r → Fin (n/16)) :
    submatrix (entries B x) s b =
      exchangeMatrix B (fun i j k => x (position n (s,b) (i,j,k))) := by
  ext i j
  rfl

theorem frequency_eq (r : ℕ) (hn : 0 < n/16) :
    ((rows (n/16) hn).iid r).avg (score (entries B x) (9*r)) =
      ExchangeMinor.frequency B r x := by
  rw [rows_iid,ExchangeMinor.frequency,← univ_product_univ,expect_product]
  apply expect_congr rfl
  intro s _
  unfold score
  apply expect_congr rfl
  intro b _
  rw [sampled]
  simp only [accept,Function.comp_apply,flag]
  split <;> rename_i h <;> simp [h]

end
end DyadicBridge
