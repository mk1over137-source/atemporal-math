/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import MinorChance

/-! # Sampled rows and columns in the two original lists -/

namespace ExchangeMinor

open Equiv Finset EightTrials
open scoped BigOperators

/-- Uniform on this finite product means r independent row choices, each
an ordered triple of distinct indices in U, and r independent columns in V. -/
abbrev Sample (N r : ℕ) :=
  (Fin r → (Fin 3 ↪ Fin (3*N))) × (Fin r → Fin N)

/-- The subsample with all 4r block indices distinct. -/
abbrev Separated (N r : ℕ) :=
  ((Fin r × Fin 3) ↪ Fin (3*N)) × (Fin r ↪ Fin N)

variable {N n r : ℕ}

/-- Forget the extra distinctness between different rows or columns. -/
def includeSample (z : Separated N r) : Sample N r :=
  (fun i => ⟨fun j => z.1 (i,j), fun _ _ e => (Prod.mk.inj (z.1.injective e)).2⟩,z.2)

theorem include_injective : Function.Injective (@includeSample N r) := by
  intro a b h
  apply Prod.ext
  · ext ⟨i,j⟩
    exact congrArg (fun s : Sample N r => (s.1 i j).val) h
  ext i
  exact congrArg (fun s : Sample N r => (s.2 i).val) h

theorem enough (h : 2*r ≤ N) : Nonempty (Separated N r) := by
  constructor
  exact (Classical.choice (Function.Embedding.nonempty_of_card_le
    (by simp only [Fintype.card_prod,Fintype.card_fin]; omega)),
    Classical.choice (Function.Embedding.nonempty_of_card_le
    (by simp only [Fintype.card_fin]; omega)))

theorem sample_nonempty (h : 2*r ≤ N) : Nonempty (Sample N r) :=
  (enough h).map includeSample

private theorem ratio (m k : ℕ) (h : 2*k ≤ m) :
    m ^ k ≤ 2 ^ k * m.descFactorial k := by
  refine (Nat.pow_le_pow_left (m := 2 * (m+1-k)) (by omega) _).trans ?_
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial m k)

theorem sample_size (h : 2*r ≤ N) :
    Fintype.card (Sample N r) ≤ 2^(4*r) * Fintype.card (Separated N r) := by
  simp only [Sample,Separated,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_embedding_eq, Fintype.card_fin]
  have hu : ((3*N).descFactorial 3)^r ≤ 2^(r*3) * (3*N).descFactorial (r*3) := by
    refine (Nat.pow_le_pow_left (Nat.descFactorial_le_pow _ _) _).trans ?_
    rw [← pow_mul, mul_comm 3 r]
    exact ratio _ _ (by omega)
  refine (Nat.mul_le_mul hu (ratio N r h)).trans_eq ?_
  rw [mul_mul_mul_comm, ← pow_add, show r * 3 + r = 4*r by omega]

/-- The quadruples of U precede all quadruples of V. -/
def uSlot (n : ℕ) (i : Fin (3*(n/16))) (k : Fin 4) : Fin n :=
  ⟨4*i.val + k.val,by omega⟩

/-- Position k in the indicated quadruple from the final list V. -/
def vSlot (n : ℕ) (i : Fin (n/16)) (k : Fin 4) : Fin n :=
  ⟨12*(n/16) + 4*i.val + k.val,by omega⟩

/-- Position in the original permutation of the indicated sampled slot. -/
def position (n : ℕ) (s : Sample (n/16) r) (a : Index r) : Fin n :=
  if h : a.2.1.val < 3 then uSlot n (s.1 a.1 ⟨a.2.1.val,h⟩) a.2.2
  else vSlot n (s.2 a.1) a.2.2

theorem position_injective (z : Separated (n/16) r) :
    Function.Injective (position n (includeSample z)) := by
  rintro ⟨i,j,k⟩ ⟨l,m,o⟩ h
  have he := congrArg Fin.val h
  simp only [position,includeSample] at he
  split at he <;> split at he <;> simp only [uSlot,vSlot] at he
  · rename_i hj hm
    change 4 * (z.1 (i,⟨j.val,hj⟩)).val + k.val = 4 * (z.1 (l,⟨m.val,hm⟩)).val + o.val at he
    have hu : z.1 (i,⟨j.val,hj⟩) = z.1 (l,⟨m.val,hm⟩) := Fin.ext (by omega)
    obtain ⟨rfl,hem⟩ := Prod.mk.inj (z.1.injective hu)
    obtain rfl : j = m := Fin.ext (congrArg (@Fin.val 3) hem)
    have hk : k = o := Fin.ext (by omega)
    rw [hk]
  · omega
  · omega
  · have hu : z.2 i = z.2 l := Fin.ext (by omega)
    obtain rfl := z.2.injective hu
    obtain rfl : j = m := Fin.ext (by omega)
    obtain rfl : k = o := Fin.ext (by omega)
    rfl

/-- Conditional probability after fixing the permutation, without
conditioning on distinctness between rows or between columns. -/
noncomputable def frequency (B : Cross (Fin n)) (r : ℕ) (x : Perm (Fin n)) : ℝ :=
  𝔼 s : Sample (n/16) r, accept B (x ∘ position n s)

end ExchangeMinor
