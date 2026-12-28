module

public import FccMeshCover
public import FccUniform

/-! Assign each simplex to a unit parent and recover an affine field from the
values of the parent vertices. -/

@[expose] public section

open Finset
open scoped Classical

noncomputable section

namespace Fcc

theorem meshPair {S : Finset Point} (hs : meshSimplex S)
    {x y : Point} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    dist x y ^ 2 = nodeWeight x + nodeWeight y := by
  have he := hs.2.2 x hx y hy hne
  unfold reducedDist at he
  linarith

theorem meshDiameter {S : Finset Point} (hs : meshSimplex S)
    {x y : Point} (hx : x ∈ S) (hy : y ∈ S) : dist x y ≤ 1 := by
  rcases eq_or_ne x y with rfl | hne
  · simp
  have hw (z : Point) : nodeWeight z ≤ 1 / 2 := by unfold nodeWeight; split <;> norm_num
  nlinarith [hw x, hw y, meshPair hs hx hy hne]

/-- Every other simplex vertex is a nearest lattice site of the auxiliary node. -/
theorem adjacentCentre {S : Finset Point} (hs : meshSimplex S)
    {c : Point} (hc : c ∈ S) (ho : c ∉ lattice) (x : Point) (hx : x ∈ S) (hne : x ≠ c) :
    x ∈ crossCell c ∧ x ∈ lattice := by
  have hd := meshPair hs hx hc hne
  have hn := hs.2.1 hc
  have hl : x ∈ lattice := by
    by_contra he
    simp only [nodeWeight, ite_eq_right ho, ite_eq_right he, zero_add] at hd
    exact (pow_ne_zero 2 (dist_ne_zero.mpr hne)) hd
  refine ⟨((crossSpec hn ho).2 x).mpr ⟨hl, ?_⟩, hl⟩
  simpa only [nodeWeight, ite_eq_left hl, ite_eq_right ho, add_zero] using hd

/-- Simplices have a site that can serve as a translation anchor. -/
theorem meshAnchor {S : Finset Point} (hs : meshSimplex S) : ∃ x ∈ S, x ∈ lattice := by
  obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.mp (by rw [hs.1]; decide : 1 < S.card)
  by_cases hl : x ∈ lattice
  · exact ⟨x, hx, hl⟩
  exact ⟨y, hy, (adjacentCentre hs hx hl y hy hne.symm).2⟩

/-- Each simplex has a unit parent. Non-site vertices are the centre of that parent. -/
theorem meshParent {S : Finset Point} (hs : meshSimplex S) :
    ∃ P : Finset Point, unitCell P ∧ (P : Set Point) ⊆ lattice ∧
      ∀ x ∈ S, x ∈ P ∨ x ∉ lattice ∧ P = crossCell x := by
  by_cases hl : (S : Set Point) ⊆ lattice
  · refine ⟨S, Or.inl ⟨hs.1, ?_⟩, hl, fun _ hx => Or.inl hx⟩
    intro x hx y hy hne
    have hd := meshPair hs hx hy hne
    rw [nodeWeight, nodeWeight, ite_eq_left (hl hx), ite_eq_left (hl hy)] at hd
    nlinarith [dist_nonneg (x := x) (y := y)]
  obtain ⟨c, hc, ho⟩ := Set.not_subset.mp hl
  have hn := hs.2.1 hc
  refine ⟨crossCell c, crossUnit hn ho, fun x hx => (((crossSpec hn ho).2 x).mp hx).1, ?_⟩
  intro x hx
  rcases eq_or_ne x c with rfl | he
  · exact Or.inr ⟨ho, rfl⟩
  exact Or.inl (adjacentCentre hs hc ho _ hx he).1

theorem parentDiameter {P : Finset Point} (hp : unitCell P)
    {x y : Point} (hx : x ∈ P) (hy : y ∈ P) : dist x y ≤ Real.sqrt 2 := by
  have h₁ : (1 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt two_pos.le, Real.sqrt_nonneg 2]
  rcases eq_or_ne x y with rfl | hne
  · rw [dist_self]
    positivity
  rcases hp with ht | ho
  · rw [ht.2 x hx y hy hne]
    exact h₁
  obtain ⟨z, _, he, hm⟩ := ho.2 x hx
  rcases eq_or_ne y z with rfl | hyz
  · exact he.le
  rw [hm y hy hne.symm hyz]
  exact h₁

/-- A simplex stays within the cell diameter of every parent vertex. -/
theorem parentNear {P S : Finset Point} (hp : unitCell P) (hs : meshSimplex S)
    (ht : ∀ y ∈ S, y ∈ P ∨ y ∉ lattice ∧ P = crossCell y)
    (x : Point) (hx : x ∈ P) (z : Point) (hz : z ∈ convexHull ℝ (S : Set Point)) :
    dist x z ≤ Real.sqrt 2 := by
  rw [dist_comm]
  apply convexHull_min _ (convex_closedBall x (Real.sqrt 2)) hz
  intro y hy
  rw [Metric.mem_closedBall, dist_comm]
  rcases ht y hy with hp' | ⟨ho, rfl⟩
  · exact parentDiameter hp hx hp'
  have he := (((crossSpec (hs.2.1 hy) ho).2 x).mp hx).2
  nlinarith [Real.sq_sqrt two_pos.le, Real.sqrt_nonneg 2]

end Fcc
