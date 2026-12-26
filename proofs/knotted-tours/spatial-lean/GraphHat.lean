/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import PolygonMotion
import PlaneNull

/-! # Lipschitz vertex functions on straight complete graphs

Use the incident edges as the rays of a single vertex motion. The fixed set
contains all other edges. At a shared endpoint use the two-ray estimate,
and on disjoint edges use compactness. -/

namespace StraightTour

open PolygonMotion PlaneNull
open scoped NNReal

local notation "J" => Set.Icc (0 : ℝ) 1

/-- Straight embedding of the complete graph, including the small-size cases. -/
structure Embedded {n : ℕ} (x : Fin n → Point) : Prop where
  /-- Different labels give different vertices. -/
  inj : Function.Injective x
  /-- No other vertex lies on the edge between two distinct vertices. -/
  off : ∀ i j k, [i,j,k].Nodup → ∀ s ∈ J, x i ≠ seg (x j) (x k) s
  /-- Edges with four distinct labels do not intersect. -/
  disjoint : ∀ i j k l, [i,j,k,l].Nodup → ∀ s ∈ J, ∀ t ∈ J,
    seg (x i) (x j) s ≠ seg (x k) (x l) t

variable {n : ℕ} {x : Fin n → Point}

private theorem reverse_seg (a b : Point) (s : ℝ) :
    seg a b s = seg b a (1 - s) := by
  rw [seg,seg,sub_smul,one_smul,smul_sub,smul_sub]
  abel

private theorem reverse_image (a b : Point) :
    seg a b '' J = seg b a '' J := by
  have sub (u v : Point) : seg u v '' J ⊆ seg v u '' J := by
    rintro _ ⟨s,hs,rfl⟩
    exact ⟨1-s,⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩,(reverse_seg u v s).symm⟩
  exact Set.Subset.antisymm (sub a b) (sub b a)

private theorem two_rays (hx : Embedded x) {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Unfolded (x i) (x j) (x k) :=
  ⟨hx.off j i k (by simp [hij.symm,hjk,hik]),hx.off k i j (by simp [hik.symm,hjk.symm,hij])⟩

private theorem clear_edge (hx : Embedded x) {i j k l : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hkl : k ≠ l) :
    Clear (x i) (x j) (seg (x k) (x l) '' J) := by
  by_cases hk : j = k
  · subst k
    exact clear_adjacent (two_rays hx hij.symm hkl hil)
  by_cases hl : j = l
  · subst l
    rw [reverse_image]
    exact clear_adjacent (two_rays hx hij.symm hk hik)
  refine clear_compact (isCompact_Icc.image ?_) ?_
  · unfold seg
    fun_prop
  rintro s hs ⟨t,ht,h⟩
  exact hx.disjoint i j k l (by simp [hij,hik,hil,hk,hl,hkl]) s hs t ht h.symm

private noncomputable def stationary (x : Fin n → Point) (i : Fin n) : Set Point :=
  ⋃ j : {j // i ≠ j}, ⋃ k : {k // i ≠ k ∧ j.val ≠ k}, seg (x j) (x k) '' J

private theorem graph_field (hx : Embedded x) (i : Fin n) :
    ∃ (K : ℝ≥0) (g : Point → ℝ), LipschitzWith K g ∧
      (∀ p ∈ stationary x i, g p = 0) ∧
      ∀ j : Fin n, i ≠ j → ∀ s ∈ J, g (seg (x i) (x j) s) = 1-s := by
  let p : {j // i ≠ j} → Point := fun j => x j
  have hv (j) : p j ≠ x i := hx.inj.ne j.property.symm
  have hu (j k) (h : j ≠ k) : Unfolded (x i) (p j) (p k) :=
    two_rays hx j.property k.property (Subtype.coe_ne_coe.mpr h)
  have ha (j) : Clear (x i) (p j) (stationary x i) :=
    clear_union fun k => clear_union fun l =>
      clear_edge hx j.property k.property l.property.1 l.property.2
  obtain ⟨K,g,hg,hs,hr⟩ := PolygonMotion.field hv hu ha
  exact ⟨K,g,hg,hs,fun j hij => hr ⟨j,hij⟩⟩

/-- A vertex hat on the whole ambient space. At least two vertices ensure that
even the prescribed value at the center is realized on an incident edge. -/
theorem hat_vertices (hn : 2 ≤ n) (hx : Embedded x) (i : Fin n) :
    ∃ (K : ℝ≥0) (g : Point → ℝ), LipschitzWith K g ∧
      (∀ j : Fin n, g (x j) = if i = j then 1 else 0) ∧
      ∀ j k : Fin n, j ≠ k → ∀ s ∈ J,
        g (seg (x j) (x k) s) = (if i = j then 1-s else 0) + (if i = k then s else 0) := by
  obtain ⟨K,g,hg,hz,hr⟩ := graph_field hx i
  refine ⟨K,g,hg,?_,?_⟩
  · intro j
    split
    · subst j
      have : Nontrivial (Fin n) :=
        Fintype.one_lt_card_iff_nontrivial.mp (by rwa [Fintype.card_fin])
      obtain ⟨k,hk⟩ := exists_ne i
      simpa [seg] using hr k hk.symm 0 ⟨le_rfl,zero_le_one⟩
    · rename_i h
      simpa [seg] using hr j h 1 ⟨zero_le_one,le_rfl⟩
  intro j k hjk s hs
  by_cases hij : i = j
  · subst j
    simpa [hjk] using hr k hjk s hs
  by_cases hik : i = k
  · subst k
    rw [reverse_seg,hr j hij _ ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩]
    simp [hij]
  have hm : seg (x j) (x k) s ∈ stationary x i :=
    Set.mem_iUnion.mpr ⟨⟨j,hij⟩,Set.mem_iUnion.mpr ⟨⟨k,hik,hjk⟩,s,hs,rfl⟩⟩
  simp [hz _ hm,hij,hik]

/-- On each straight edge the hat is the linear interpolation of its endpoint values. -/
theorem hat (hn : 2 ≤ n) (hx : Embedded x) (i : Fin n) :
    ∃ (K : ℝ≥0) (g : Point → ℝ), LipschitzWith K g ∧
      ∀ j k : Fin n, j ≠ k → ∀ s ∈ J,
        g (seg (x j) (x k) s) = (if i = j then 1-s else 0) + (if i = k then s else 0) := by
  obtain ⟨K,g,hg,_,he⟩ := hat_vertices hn hx i
  exact ⟨K,g,hg,he⟩

end StraightTour
