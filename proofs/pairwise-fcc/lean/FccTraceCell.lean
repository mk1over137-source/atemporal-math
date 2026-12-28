module

public import FccCharts
import FccIdeal
import FccOverlap
import FccInterpolateCells
import FccLifts
import FccGrid
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-! P28. Place a small open ball inside a unit tetrahedron incident to each
oriented bond. Distinct bonds have disjoint test balls. -/

@[expose] public section

noncomputable section

open Finset Metric
open scoped Classical

namespace Fcc

/-- One quarter of the way from the first endpoint to the second. -/
def pivot (x y : Point) : Point := x + (1 / 4 : ℝ) • (y - x)

private theorem baseCell :
    ∃ P : Finset Point, P.card = 4 ∧ unitClique P ∧ (P : Set Point) ⊆ lattice ∧
      0 ∈ P ∧ overlapBasis 0 ∈ P := by
  let S := univ.image overlapBasis
  have hm (x : Point) (hx : x ∈ S) : ∃ i, overlapBasis i = x :=
    (mem_image.mp hx).imp fun _ h => h.2
  have h0 : 0 ∉ S := by
    intro h
    obtain ⟨i, hi⟩ := hm _ h
    simpa [hi] using (overlapBasis_unit i).2
  refine ⟨insert 0 S, ?_, ?_, ?_, mem_insert_self .., mem_insert_of_mem
    (mem_image_of_mem _ (mem_univ 0))⟩
  · rw [card_insert_of_notMem h0, show S = univ.image overlapBasis from rfl,
      card_image_of_injective _ overlapBasis.injective, card_univ, Fintype.card_fin]
  · intro x hx y hy h
    rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
    · exact (h rfl).elim
    · obtain ⟨j, rfl⟩ := hm _ hy
      rw [dist_zero_left, (overlapBasis_unit j).2]
    · obtain ⟨i, rfl⟩ := hm _ hx
      rw [dist_zero_right, (overlapBasis_unit i).2]
    obtain ⟨i, rfl⟩ := hm _ hx
    obtain ⟨j, rfl⟩ := hm _ hy
    exact overlapBasis_dist i j (fun he => h (congrArg _ he))
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact (centre_mem one_pos).1
  obtain ⟨i, rfl⟩ := hm _ hx
  exact (overlapBasis_unit i).1

private theorem baseBall {P : Finset Point} (hn : P.card = 4) (hc : unitClique P)
    (hl : (P : Set Point) ⊆ lattice) {x y : Point} (hx : x ∈ P) (hy : y ∈ P) :
    ∃ z : Point, ∃ t : ℝ, 0 < t ∧
      ball z t ⊆ convexHull ℝ (P : Set Point) ∩ ball (pivot x y) (1 / 8) := by
  let hb := vertexBasis (meshFull (tetraSimplex hn hl hc))
  have ht : affineSpan ℝ (P : Set Point) = ⊤ := by
    have h : Set.range ⇑hb = (P : Set Point) := by
      ext z
      exact ⟨by rintro ⟨w, rfl⟩; exact w.property, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩
    rw [← h, hb.tot]
  have hs := convex_convexHull ℝ (P : Set Point)
  have hi := hs.interior_nonempty_iff_affineSpan_eq_top.mpr (by rw [affineSpan_convexHull, ht])
  have hp : pivot x y ∈ closure (interior (convexHull ℝ (P : Set Point))) := by
    rw [hs.closure_interior_eq_closure_of_nonempty_interior hi]
    exact subset_closure (hs.add_smul_sub_mem (subset_convexHull ℝ _ hx)
      (subset_convexHull ℝ _ hy) (by norm_num : (1 / 4 : ℝ) ∈ Set.Icc 0 1))
  obtain ⟨z, hz, he⟩ := Metric.mem_closure_iff.mp hp (1 / 8) (by norm_num)
  obtain ⟨t, ht, hm⟩ := Metric.isOpen_iff.mp (isOpen_interior.inter isOpen_ball) z
    ⟨hz, mem_ball.mpr ((dist_comm _ _).trans_lt he)⟩
  exact ⟨z, t, ht, hm.trans (Set.inter_subset_inter_left _ interior_subset)⟩

private theorem mapBall (R : OrthogonalMap) (x z v : Point) (t : ℝ)
    {P : Finset Point}
    (h : ball z t ⊆ convexHull ℝ (P : Set Point) ∩ ball (pivot 0 v) (1 / 8)) :
    ball (x + R z) t ⊆ convexHull ℝ ((P.image fun w => x + R w) : Set Point) ∩
      ball (pivot x (x + R v)) (1 / 8) := by
  let f : Point →ᵃ[ℝ] Point := ⟨fun q => x + R q, R.toLinearEquiv.toLinearMap, by
    intro p u
    change x + R (u + p) = R u + (x + R p)
    rw [map_add, add_left_comm]⟩
  intro y hy
  obtain ⟨u, rfl⟩ : ∃ u, x + R u = y :=
    ⟨R.symm (y - x), by rw [R.apply_symm_apply, add_sub_cancel]⟩
  rw [mem_ball, dist_add_left, R.isometry.dist_eq] at hy
  obtain ⟨hc, hd⟩ := h (mem_ball.mpr hy)
  constructor
  · rw [coe_image]
    exact (f.image_convexHull _).subset (Set.mem_image_of_mem f hc)
  rw [mem_ball, pivot, add_sub_cancel_left, dist_add_left, ← map_smul, R.isometry.dist_eq]
  simpa only [pivot, zero_add, sub_zero] using mem_ball.mp hd

/-- A uniform test radius works simultaneously for all lattice bonds. -/
theorem edgeBall :
    ∃ t : ℝ, 0 < t ∧ ∀ x ∈ lattice, ∀ y ∈ lattice, ‖y - x‖ = 1 →
      ∃ (F : Finset Point) (z : Point), F.card = 4 ∧ unitClique F ∧
        (F : Set Point) ⊆ lattice ∧ x ∈ F ∧ y ∈ F ∧
        ball z t ⊆ convexHull ℝ (F : Set Point) ∩ ball (pivot x y) (1 / 8) := by
  obtain ⟨P, hn, hc, hl, hx, hy⟩ := baseCell
  obtain ⟨z, t, ht, hb⟩ := baseBall hn hc hl hx hy
  refine ⟨t, ht, ?_⟩
  intro x h₁ y h₂ hu
  obtain ⟨R, hr, he⟩ := idealTransitive (overlapBasis_unit 0).1 (overlapBasis_unit 0).2
    (sub_mem_lattice h₂ h₁) hu
  have he' : x + R (overlapBasis 0) = y := by rw [he, add_sub_cancel]
  let f := fun w => x + R w
  have hi : Function.Injective f := fun _ _ h => R.injective (add_left_cancel h)
  refine ⟨P.image f, x + R z, (card_image_of_injective _ hi).trans hn, ?_, ?_, ?_,
    mem_image.mpr ⟨_, hy, he'⟩, ?_⟩
  · intro u hu v hv hne
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    rw [show f i = x + R i from rfl, show f j = x + R j from rfl, dist_add_left,
      R.isometry.dist_eq]
    exact hc _ hi _ hj (fun h => hne (congrArg f h))
  · intro u h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    exact add_mem_lattice h₁ (hr.subset (Set.mem_image_of_mem R (hl hi)))
  · exact mem_image.mpr ⟨_, hx, by simp [f]⟩
  simpa only [he'] using mapBall R x z _ _ hb

end Fcc
