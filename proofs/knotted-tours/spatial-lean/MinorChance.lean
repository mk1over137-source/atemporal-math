/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import MinorSpatial
import MinorTail

/-! # Success probability for any prescribed injection of the sampled slots -/

namespace ExchangeMinor

open Equiv Finset EightTrials
open scoped BigOperators
noncomputable section

/-- Ordered vertex slots for the r rows and r columns. -/
abbrev Index (r : ℕ) := Fin r × Fin 4 × Fin 4

variable {r n : ℕ}

/-- Reciprocal of the number of ordered injections into the witness pool. -/
def poolRate (r : ℕ) : ℝ := 1 / Fintype.card (Index r ↪ Fin (28*r+3))

theorem poolRate_pos (r : ℕ) : 0 < poolRate r := by
  rw [poolRate,Fintype.card_embedding_eq]
  simp only [Fintype.card_fin,Fintype.card_prod]
  apply one_div_pos.mpr
  exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))

/-- Indicator that the integer determinant has 2-adic valuation at most 9r. -/
def accept (B : Cross (Fin n)) (z : Index r → Fin n) : ℝ :=
  if (2 : ℤ) ^ (9*r+1) ∣ (exchangeMatrix B (fun i j k => z (i,j,k))).det then 0 else 1

theorem accept_bounds (B : Cross (Fin n)) (z : Index r → Fin n) :
    accept B z ∈ Set.Icc (0:ℝ) 1 := by
  unfold accept
  split <;> simp

variable {B : Cross (Fin n)}

private theorem hit (h : Witnesses B) (e : Fin (28*r+3) ↪ Fin n) :
    ∃ u : Index r ↪ Fin (28*r+3), accept B (e ∘ u) = 1 := by
  let S := univ.map e
  obtain ⟨y,hy⟩ := h S r (by simp [S])
  have hex (a : Index r) : ∃ b, e b = (y a).val := by
    obtain ⟨b,_,hb⟩ := mem_map.mp (y a).property
    exact ⟨b,hb⟩
  choose u hu using hex
  have inj : Function.Injective u := fun a b hab => y.injective (Subtype.ext
    ((hu a).symm.trans ((congrArg e hab).trans (hu b))))
  refine ⟨⟨u,inj⟩,?_⟩
  change accept B (e ∘ u) = 1
  rw [show e ∘ u = fun a => (y a).val from funext hu,accept]
  simp only [hy, ↓reduceIte]

theorem pool_probability (h : Witnesses B) (e : Fin (28*r+3) ↪ Fin n) :
    poolRate r ≤ 𝔼 u : Index r ↪ Fin (28*r+3), accept B (e ∘ u) := by
  obtain ⟨u,hu⟩ := hit h e
  rw [expect_eq_sum_div_card, card_univ,poolRate]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact hu.ge.trans (single_le_sum (f := fun z : Index r ↪ Fin (28*r+3) => accept B (e ∘ z))
    (fun z _ => (accept_bounds B (e ∘ z)).1) (mem_univ u))

theorem chance (h : Witnesses B) (hn : 28*r+3 ≤ n) (p : Index r → Fin n)
    (hp : Function.Injective p) :
    poolRate r ≤ 𝔼 x : Perm (Fin n), accept B (x ∘ p) := by
  let e : Fin (28*r+3) ↪ Fin n := Fin.castLEEmb hn
  have : Nonempty (Index r ↪ Fin (28*r+3)) := ⟨(hit h e).choose⟩
  have he : poolRate r ≤ 𝔼 x : Perm (Fin n),
     𝔼 u : Index r ↪ Fin (28*r+3), accept B ((x ∘ e) ∘ u) :=
    le_expect univ_nonempty (fun x _ => pool_probability h (e.trans x.toEmbedding))
  rw [expect_comm] at he
  refine he.trans (expect_le univ_nonempty fun u _ => le_of_eq ?_)
  obtain ⟨δ,hδ⟩ := Perm.exists_extending_pair p (e ∘ u) hp
    (e.injective.comp u.injective)
  refine Fintype.expect_equiv (Equiv.mulRight δ) _ _ (fun x => ?_)
  apply congrArg (accept B)
  funext i
  simp [hδ]

end
end ExchangeMinor
