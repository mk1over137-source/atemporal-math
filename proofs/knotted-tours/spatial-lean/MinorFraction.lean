/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import MinorLists

/-! # Positive density of good minors before fixing the permutation -/

namespace ExchangeMinor

open Equiv Finset EightTrials
open scoped BigOperators

private theorem sum_bound {α β : Type*} [Fintype α] [Fintype β]
    (f : β → ℝ) (t : α ↪ β) {a : ℝ}
    (h : ∀ i, a ≤ f (t i)) (hp : ∀ j, 0 ≤ f j) :
    (Fintype.card α : ℝ) * a ≤ ∑ j, f j := by
  calc
    _ = ∑ _ : α, a := by simp
    _ ≤ ∑ i : α, f (t i) := sum_le_sum fun i _ => h i
    _ = ∑ j ∈ univ.map t, f j := (sum_map _ _ _).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hp j)

variable {n r : ℕ}

/-- A uniform positive lower bound for the unconditional success probability. -/
noncomputable def floorRate (r : ℕ) : ℝ := poolRate r / 2^(4*r)

theorem floorRate_pos (r : ℕ) : 0 < floorRate r :=
  div_pos (poolRate_pos _) (by positivity)

theorem frequency_mean {B : Cross (Fin n)} (h : Witnesses B)
    (hn : 28*r+3 ≤ n) (hr : 2*r ≤ n/16) :
    floorRate r ≤ 𝔼 x, frequency B r x := by
  let N := n / 16
  have hp : (0:ℝ) < Fintype.card (Sample N r) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (sample_nonempty hr))
  let f (s : Sample N r) := 𝔼 x : Perm (Fin n), accept B (x ∘ position n s)
  have hl (z : Separated N r) : poolRate r ≤ f (includeSample z) :=
    chance h hn _ (position_injective z)
  have hg (s : Sample N r) : 0 ≤ f s :=
    expect_nonneg fun x _ => (accept_bounds B (x ∘ position n s)).1
  simp only [frequency]
  rw [expect_comm,expect_eq_sum_div_card,card_univ,le_div_iff₀ hp]
  apply le_trans _ (sum_bound f ⟨includeSample,include_injective⟩ hl hg)
  have hh : (Fintype.card (Sample N r) : ℝ) ≤
      2^(4*r) * Fintype.card (Separated N r) := by exact_mod_cast sample_size hr
  refine (mul_le_mul_of_nonneg_left hh (floorRate_pos r).le).trans_eq ?_
  unfold floorRate
  field_simp

end ExchangeMinor
