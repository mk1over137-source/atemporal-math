module

public import FccGradient
import FccInterpolateCells

/-! P19 and P27. Interpolation specified on parents fixes the map throughout the ball. -/

public section

open Finset Metric
open scoped Classical

namespace Fcc

private theorem meshClique {S F : Finset Point} (hs : meshSimplex S)
    (hf : F ⊆ S) (hl : (F : Set Point) ⊆ lattice) : unitClique F := by
  intro x hx y hy hn
  have h := meshPair hs (hf hx) (hf hy) hn
  rw [nodeWeight, nodeWeight, ite_eq_left (hl hx), ite_eq_left (hl hy)] at h
  nlinarith [dist_nonneg (x := x) (y := y)]

private theorem crossPiece {S : Finset Point} {u : Point → Point} (hs : meshSimplex S)
    {c : Point} (hc : c ∈ S) (ho : c ∉ lattice) (hi : interpolates u (crossCell c)) :
    affinePiece u S := by
  have hg := hs.2.1 hc
  have he := hi.2 (crossSpec hg ho).1
  dsimp only at he
  rw [crossMean hg ho] at he
  have hm : S.erase c ⊆ crossCell c := fun y hy =>
    (adjacentCentre hs hc ho y (mem_erase.mp hy).2 (mem_erase.mp hy).1).1
  have h := he.2 (S.erase c) hm (by rw [card_erase_of_mem hc, hs.1])
    (meshClique hs (erase_subset _ _) fun y hy => (((crossSpec hg ho).2 y).mp (hm hy)).1)
  rwa [insert_erase hc] at h

/-- Every prescribed construction is affine on each simplex meeting its open ball,
and has the prescribed mean at any auxiliary vertex. -/
theorem constructionPiece {α T C : ℝ} {X : Finset Point} {u : Point → Point}
    (h : construction α T C X u) {S : Finset Point} (hs : meshSimplex S) {z : Point}
    (hz : z ∈ ball (0 : Point) (6 * T)) (hh : z ∈ convexHull ℝ (S : Set Point)) :
    affinePiece u S ∧ ∀ y ∈ S, nodeField u y = u y := by
  obtain ⟨P, hp, hl, -, ht⟩ := patchParent hs hz hh
  have hI := h.2.2.2.2.1
  have hcross (y : Point) (hy : y ∈ S) (ho : y ∉ lattice) : P = crossCell y :=
    ((ht y hy).resolve_left fun h' => ho (hl h').1).2
  constructor
  · by_cases ha : (S : Set Point) ⊆ lattice
    · have hm : (S : Set Point) ⊆ latticePatch (6 * T + 2) :=
        fun y hy => hl ((ht y hy).resolve_right fun he => he.1 (ha hy))
      exact (hI S (.inl ⟨hs.1, meshClique hs (Subset.refl _) ha⟩) hm).1.1 hs.1
    obtain ⟨c, hc, ho⟩ := Set.not_subset.mp ha
    apply crossPiece hs hc ho
    rw [← hcross c hc ho]
    exact (hI P hp hl).1
  intro y hy
  by_cases ho : y ∈ lattice
  · exact ite_eq_left ho
  have hi := (hI P hp hl).1
  rw [hcross y hy ho] at hi
  have he := hi.2 (crossSpec (hs.2.1 hy) ho).1
  dsimp only at he
  rw [crossMean (hs.2.1 hy) ho] at he
  rw [nodeField, ite_eq_right ho, he.1]

/-- The mesh extension recovers any prescribed construction on its open ball. -/
theorem constructionMesh {α T C : ℝ} {X : Finset Point} {u : Point → Point}
    (h : construction α T C X u) : Set.EqOn (meshMap u) u (ball 0 (6 * T)) := by
  intro z hz
  obtain ⟨S, hs, hh⟩ := meshCover z
  obtain ⟨⟨A, b, ha⟩, hn⟩ := constructionPiece h hs hz hh
  rw [meshOn hs u hh, ha z hh]
  exact simplexAffine _ _ b A (fun y hy => (hn y hy).trans (ha y (subset_convexHull ℝ _ hy))) z

end Fcc
