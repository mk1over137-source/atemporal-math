/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import MinorSplit
import MinorSchur

/-! # Packing fresh rows and columns in disjoint triangles -/

namespace ExchangeMinor

open Finset TriangleRank Matrix

variable {α : Type*} {q : ℕ}

/-- The three triangles of one row and the triangle of its matching column. -/
abbrev Packet (α : Type*) := Fin 4 → Finset α

/-- The entry without the external factor two. -/
def entry {R : Type*} [Ring R] {V : Type*} (L : V → V → R) (x y : Fin 4 → V) : R :=
  L (x 0) (x 2) * L (x 1) (y 3) - L (x 1) (x 2) * L (x 0) (y 3)

/-- The matrix of local entries on a given packet family. -/
def minor {R : Type*} [Ring R] {V : Type*} (L : V → V → R)
    (A : Fin q → Fin 4 → V) : Matrix (Fin q) (Fin q) R :=
  of fun i j => entry L (A i) (A j)

/-- Append one row and column, using the sum equivalence for the new index. -/
def append {V : Type*} (A : Fin q → V) (x : V) : Fin (q+1) → V :=
  (Sum.elim A (fun _ : Fin 1 => x)) ∘ finSumFinEquiv.symm

variable [DecidableEq α]

/-- Every vertex in a packet. -/
def support (x : Packet α) : Finset α := univ.biUnion x

/-- A packet of four pairwise disjoint triangles in the prescribed pool. -/
structure Valid (S : Finset α) (x : Packet α) : Prop where
  size : ∀ j, #(x j) = 3
  inside : support x ⊆ S
  disjoint : Pairwise (fun i j => Disjoint (x i) (x j))

/-- A family packing with twelve distinct vertices per index. -/
structure Packed (S : Finset α) (A : Fin q → Packet α) : Prop where
  valid : ∀ i, Valid S (A i)
  apart : Pairwise (fun i j => Disjoint (support (A i)) (support (A j)))

variable {S T : Finset α} {A : Fin q → Packet α} {x : Packet α}

theorem part_support (x : Packet α) (i : Fin 4) : x i ⊆ support x :=
  subset_biUnion_of_mem _ (mem_univ i)

theorem size_bound (h : Packed S A) :
    #(univ.biUnion (fun i => support (A i))) ≤ 12*q := by
  have hb (i : Fin q) : #(support (A i)) ≤ 12 := by
    apply card_biUnion_le.trans
    simp [(h.valid i).size]
  apply card_biUnion_le.trans
  exact (sum_le_sum (fun i _ => hb i)).trans (by simp [Nat.mul_comm])

theorem packed_append (h : Packed S A) (hx : Valid S x)
    (hu : ∀ i, Disjoint (support (A i)) (support x)) :
    Packed S (append A x) := by
  let e : Fin (q+1) ≃ Fin q ⊕ Fin 1 := finSumFinEquiv.symm
  let y := Sum.elim A (fun _ : Fin 1 => x)
  refine ⟨?_,?_⟩
  · intro i
    change Valid S (y (e i))
    cases e i with
    | inl u => exact h.valid u
    | inr _ => exact hx
  intro i j hij
  have ne := e.injective.ne hij
  change Disjoint (support (y (e i))) (support (y (e j)))
  generalize e i = a, e j = b at ne ⊢
  cases a with
  | inl u =>
    cases b with
    | inl v => exact h.apart (fun eq => ne (congrArg Sum.inl eq))
    | inr _ => exact hu u
  | inr u =>
    cases b with
    | inl v => exact (hu v).symm
    | inr v => exact (ne (congrArg Sum.inr (Subsingleton.elim u v))).elim

theorem together {a b c d : Finset α}
    (ha : #a = 3) (hb : #b = 3) (hc : #c = 3) (hd : #d = 3)
    (hS : a ∪ c ⊆ S) (hT : T ⊆ S) (h : Disjoint (a ∪ c) T)
    (hac : Disjoint a c) (hbd : Disjoint b d) (hbt : b ⊆ T) (hdt : d ⊆ T) :
    Valid S ![a,b,c,d] := by
  have ha' := (subset_union_left (s₂ := c) (s₁ := a)).trans hS
  have hc' := (subset_union_right (s₂ := c) (s₁ := a)).trans hS
  have hb' := hbt.trans hT
  have hd' := hdt.trans hT
  have hab := h.mono subset_union_left hbt
  have had := h.mono subset_union_left hdt
  have hcb := h.mono subset_union_right hbt
  have hcd := h.mono subset_union_right hdt
  refine ⟨?_,?_,?_⟩
  · intro i
    fin_cases i <;> assumption
  · apply biUnion_subset.mpr
    intro i _
    fin_cases i <;> assumption
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim | assumption | exact Disjoint.symm (by assumption)

end ExchangeMinor
