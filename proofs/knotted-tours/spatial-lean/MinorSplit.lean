/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import TriangleRank

/-! # Fresh linked triangles and high-rank splits

The rank estimate is used on the remaining vertex set. Families of
triangles on one side of a split need not be disjoint from each other.
-/

namespace ExchangeMinor

open Finset TriangleRank

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Restrict a linking table along an embedding of vertex labels. -/
def restrict (L : Link α) (f : β ↪ α) : Link β :=
  fun a b => L (a.map f) (b.map f)

variable {L : Link α}

theorem restrict_tetra (f : β ↪ α) (h : Tetra L) : Tetra (restrict L f) := by
  intro a b c d i j k hn
  simpa [restrict] using h (f a) (f b) (f c) (f d) (f i) (f j) (f k)
    (hn.map f.injective)

theorem restrict_parity (f : β ↪ α) (h : Parity L) : Parity (restrict L f) := by
  intro a b c d i j hn
  simpa [restrict] using h (f a) (f b) (f c) (f d) (f i) (f j) (hn.map f.injective)

private theorem linked_six {F : Link (Fin 6)} (h : Parity F) :
    ∃ a b, #a = 3 ∧ #b = 3 ∧ Disjoint a b ∧ F a b = 1 := by
  by_contra! bad
  have z (a b : Finset (Fin 6)) (ha : #a = 3) (hb : #b = 3) (hd : Disjoint a b) :
      F a b = 0 := by
    have h' : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
    exact h' _ (bad a b ha hb hd)
  have hh := h 0 1 2 3 4 5 (by decide)
  simp (disch := decide) [z] at hh

omit [DecidableEq α] [DecidableEq β] in
theorem lands_in (S : Finset α) (f : β ↪ α) (hf : ∀ i, f i ∈ S) (t : Finset β) :
    t.map f ⊆ S := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_map.mp hi
  exact hf j

theorem linked (h : Parity L) (S : Finset α) (hs : 6 ≤ #S) :
    ∃ a b, #a = 3 ∧ #b = 3 ∧ a ⊆ S ∧ b ⊆ S ∧ Disjoint a b ∧ L a b = 1 := by
  obtain ⟨j⟩ : Nonempty (Fin 6 ↪ S) :=
    Function.Embedding.nonempty_of_card_le (by simpa)
  let f := j.trans (Function.Embedding.subtype (fun x => x ∈ S))
  have hf : ∀ i, f i ∈ S := fun i => (j i).property
  obtain ⟨a,b,ha,hb,hd,he⟩ := linked_six (restrict_parity f h)
  exact ⟨_,_,(card_map f).trans ha,(card_map f).trans hb,lands_in S f hf a,
    lands_in S f hf b,(disjoint_map f).mpr hd,he⟩

/-- View triangles on a fresh subset as triangles on all labels. -/
def included {S : Finset α} {U : Finset S} (x : Triangle U) : Finset α :=
  x.val.map (Function.Embedding.subtype (fun a => a ∈ S))

omit [DecidableEq α] in
theorem included_card {S : Finset α} {U : Finset S} (x : Triangle U) : #(included x) = 3 :=
  (card_map _).trans x.property.1

omit [DecidableEq α] in
theorem included_mem {S : Finset α} {U : Finset S} (x : Triangle U) : included x ⊆ S :=
  lands_in _ _ (fun i => i.property) _

omit [DecidableEq α] in
theorem included_disjoint {S : Finset α} {U V : Finset S} (h : Disjoint U V)
    (x : Triangle U) (y : Triangle V) : Disjoint (included x) (included y) :=
  (disjoint_map _).mpr (h.mono x.property.2 y.property.2)

theorem split_rank (hl : Tetra L) (hr : Tetra (flip L)) (hc : Parity L)
    (S : Finset α) (q : ℕ) (hs : 12*q + 9 ≤ #S) :
    ∃ U V : Finset S, Disjoint U V ∧
      q < (table L (fun x : Triangle U => included x) (fun y : Triangle V => included y)).rank := by
  let f := Function.Embedding.subtype (fun a => a ∈ S)
  have hb := rank_bound (restrict L f) (restrict_tetra f hl) (restrict_tetra f hr)
    (restrict_parity f hc)
  rw [Fintype.card_coe] at hb
  have hq : q < linkRank (restrict L f) := by omega
  obtain ⟨U,_,hu⟩ := Finset.lt_sup_iff.mp hq
  obtain ⟨V,_,hv⟩ := Finset.lt_sup_iff.mp hu
  split at hv
  next h => exact ⟨U,V,h,hv⟩
  exact (Nat.not_lt_zero _ hv).elim

end ExchangeMinor
