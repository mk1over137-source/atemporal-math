/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import MinorPack
import LinkParity

/-! # A full-rank alternating minor on disjoint triangles

At each step take one linked pair first. A high-rank split in the
remaining pool gives a choice of the other two triangles such that the
old determinant extends to a nonzero determinant. Only one row and one
column from the split are retained.
-/

namespace ExchangeMinor

open Finset TriangleRank Matrix

variable {α X Y : Type*} {q : ℕ} {L : Link α} {A : Fin q → Packet α}

private theorem select [Fintype Y] {a c : Finset α} (f : X → Finset α) (g : Y → Finset α)
    (hm : (minor L A).det ≠ 0) (hac : L a c = 1) (hr : q+1 < (table L f g).rank) :
    ∃ i j, (minor L (append A ![a,f i,c,g j])).det ≠ 0 := by
  let M := minor L A
  let B : Matrix (Fin q) Y (ZMod 2) := of fun u j => entry L (A u) ![a,a,c,g j]
  let C : Matrix X (Fin q) (ZMod 2) := of fun i v => entry L ![a,f i,c,c] (A v)
  let D := table L f g - vecMulVec (fun i => L (f i) c) (fun j => L a (g j))
  have hh : q < D.rank := rank_corrected _ _ _ hr
  obtain ⟨i,j,h⟩ := extend M B C D hm hh
  refine ⟨i,j,?_⟩
  let x := ![a,f i,c,g j]
  let e : Fin q ⊕ Fin 1 ≃ Fin (q+1) := finSumFinEquiv
  let V := Sum.elim A (fun _ : Fin 1 => x)
  let K : Matrix (Fin q ⊕ Fin 1) (Fin q ⊕ Fin 1) (ZMod 2) :=
    of fun k l => entry L (V k) (V l)
  have eq : K = border M B C D i j := by
    ext u v
    cases u <;> cases v <;> try rfl
    change L a c * L (f i) (g j) - _ = L (f i) (g j) - _
    rw [hac,one_mul]
    rfl
  change (reindex e e K).det ≠ 0
  rwa [det_reindex_self,eq]

variable [DecidableEq α] {S : Finset α}

private theorem fresh (hl : Tetra L) (hr : Tetra (flip L)) (hc : Parity L)
    (hm : (minor L A).det ≠ 0) (hs : 12*q + 27 ≤ #S) :
    ∃ x, Valid S x ∧ (minor L (append A x)).det ≠ 0 := by
  obtain ⟨a,c,ha,hc',ha',hc'',hdis,hone⟩ := linked hc S (by omega)
  let T := S \ (a ∪ c)
  have ht : 12*(q+1) + 9 ≤ #T := by
    have : #(a ∪ c) = 6 := by rw [card_union_of_disjoint hdis,ha,hc']
    exact (show 12*(q+1)+9 ≤ #S - #(a ∪ c) by omega).trans (le_card_sdiff _ _)
  obtain ⟨U,V,huv,hg⟩ := split_rank hl hr hc T (q+1) ht
  obtain ⟨i,j,h⟩ := select _ _ hm hone hg
  exact ⟨_,together ha (included_card i) hc' (included_card j)
    (union_subset ha' hc'') (sdiff_subset (t := a ∪ c)) disjoint_sdiff hdis
    (included_disjoint huv i j) (included_mem i) (included_mem j),h⟩

/-- For r rows and columns we use 4r mutually disjoint triangles. -/
theorem packet_minor (hl : Tetra L) (hr : Tetra (flip L)) (hc : Parity L)
    (r : ℕ) (hs : 24*r + 3 ≤ #S) :
    ∃ A : Fin r → Packet α, Packed S A ∧ (minor L A).det ≠ 0 := by
  induction r with
  | zero =>
    refine ⟨Fin.elim0,⟨fun i => i.elim0,fun i => i.elim0⟩,?_⟩
    rw [det_isEmpty]
    exact one_ne_zero
  | succ q ih =>
    obtain ⟨A,hA,hm⟩ := ih (by omega)
    let U := univ.biUnion fun i => support (A i)
    have hu : #U ≤ 12*q := size_bound hA
    have hb : 12*q + 27 ≤ #(S \ U) :=
      (show 12*q + 27 ≤ #S - #U by omega).trans (le_card_sdiff _ _)
    obtain ⟨x,hx,he⟩ := fresh hl hr hc hm hb
    refine ⟨_,packed_append hA ⟨hx.size,hx.inside.trans sdiff_subset,hx.disjoint⟩ ?_,he⟩
    exact fun i => disjoint_sdiff.mono
      (subset_biUnion_of_mem (fun j => support (A j)) (mem_univ i)) hx.inside

/-- Direct formulation for a crossing table with the projected edge identity. -/
theorem diagram_minor {D : α → α → ZMod 2} {W : Finset α → α → ZMod 2}
    (h : LinkParity.Diagram D W L) (r : ℕ) (hs : 24*r + 3 ≤ #S) :
    ∃ A : Fin r → Packet α, Packed S A ∧ (minor (LinkParity.link L) A).det ≠ 0 :=
  packet_minor (LinkParity.tetra _) (LinkParity.tetra_flip _) h.parity r hs

end ExchangeMinor
