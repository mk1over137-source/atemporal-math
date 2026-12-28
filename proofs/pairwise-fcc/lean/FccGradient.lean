module

public import FccGradientBound
import Mathlib.Analysis.Convex.Measure
import Mathlib.Topology.LocallyFinite
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-! P19. A finite closed mesh cover on each ball, continuity, and almost everywhere
gradient control by the rotations on the parent cells. -/

public section

open Finset MeasureTheory
open scoped Topology

namespace Fcc

/-- Finitely many closed simplices suffice on a bounded ball. -/
theorem finiteMeshCover (r : ℝ) :
    ∃ I : Finset (Finset Point), (∀ S ∈ I, meshSimplex S) ∧
      ∀ x ∈ Metric.closedBall (0 : Point) r, ∃ S ∈ I, x ∈ convexHull ℝ (S : Set Point) := by
  classical
  let F := gridFinite (|r| + 1) (by positivity)
  refine ⟨F.toFinset.powerset.filter meshSimplex, fun _ h => (mem_filter.mp h).2, ?_⟩
  intro x hx
  obtain ⟨S, hs, hg⟩ := meshCover x
  refine ⟨S, mem_filter.mpr ⟨mem_powerset.mpr ?_, hs⟩, hg⟩
  intro y hy
  refine F.mem_toFinset.mpr ⟨hs.2.1 hy, Metric.mem_closedBall.mpr ?_⟩
  have hd : dist x y ≤ 1 := by
    apply convexHull_min _ (convex_closedBall y 1) hg
    exact fun _ hz => Metric.mem_closedBall.mpr (meshDiameter hs hz hy)
  linarith [dist_triangle y x 0, Metric.mem_closedBall.mp hx, le_abs_self r, dist_comm x y]

/-- Gluing uses the common values on the closed intersections, including centre nodes. -/
theorem meshContinuousOn (w : Point → Point) (r : ℝ) :
    ContinuousOn (meshMap w) (Metric.ball (0 : Point) r) := by
  obtain ⟨I, hi, hc⟩ := finiteMeshCover r
  let H (i : I) := convexHull ℝ (i.val : Set Point)
  have hcl (i : I) : IsClosed (H i) := i.val.finite_toSet.isClosed_convexHull ℝ
  have hct (i : I) : ContinuousOn (meshMap w) (H i) := by
    obtain ⟨A, b, ha⟩ := meshAffine (hi _ i.property) w
    have hh : Continuous (fun x => b + A x) :=
      continuous_const.add A.continuous_of_finiteDimensional
    exact hh.continuousOn.congr (fun x hx => ha x hx)
  refine ((locallyFinite_of_finite H).continuousOn_iUnion hcl hct).mono ?_
  intro x hx
  obtain ⟨S, hs, hg⟩ := hc x (Metric.ball_subset_closedBall hx)
  exact Set.mem_iUnion.mpr ⟨⟨S, hs⟩, hg⟩

/-- Excluding the finite union of null convex frontiers gives an open neighbourhood
of almost every point in the ball on which a single affine formula is valid. -/
theorem ae_meshInterior (r : ℝ) :
    ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Point) r),
      ∃ S, meshSimplex S ∧ x ∈ interior (convexHull ℝ (S : Set Point)) := by
  obtain ⟨I, hi, hc⟩ := finiteMeshCover r
  have he : ∀ᵐ x ∂volume, ∀ i : I, x ∉ frontier (convexHull ℝ (i.val : Set Point)) := by
    refine ae_all_iff.mpr fun i => ?_
    rw [ae_iff]
    simp only [not_not, Set.ofPred_mem_eq]
    exact (convex_convexHull _ _).addHaar_frontier volume
  rw [ae_restrict_iff' measurableSet_ball]
  filter_upwards [he] with x hx h
  obtain ⟨S, hs, hg⟩ := hc x (Metric.ball_subset_closedBall h)
  exact ⟨S, hi _ hs, by_contra fun hn => hx ⟨S, hs⟩ ⟨subset_closure hg, hn⟩⟩

/-- Uniform pointwise error on each cell yields a uniform bound on the distance of
the gradient to a proper rotation, almost everywhere on the ball. -/
theorem meshGradientControl :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ r ε : ℝ, ∀ w : Point → Point,
      (∀ P : Finset Point, unitCell P → (P : Set Point) ⊆ latticePatch (r + 2) →
        ∃ (R : OrthogonalMap) (b : Point), isRotation R ∧
          ∀ y ∈ P, dist (w y) (b + R y) ≤ ε) →
      ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Point) r),
        DifferentiableAt ℝ (meshMap w) x ∧ ∃ R : OrthogonalMap, isRotation R ∧
          ‖fderiv ℝ (meshMap w) x - R.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ K * ε := by
  obtain ⟨K, hk, hslope⟩ := meshSlopeBound
  refine ⟨K, hk, ?_⟩
  intro r ε w hw
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_meshInterior r] with x hx hi
  obtain ⟨S, hs, hg⟩ := hi
  obtain ⟨P, hp, hl, _, ht⟩ := patchParent hs hx (interior_subset hg)
  obtain ⟨R, b, hr, he⟩ := hw P hp hl
  obtain ⟨A, c, ha⟩ := meshAffine hs w
  let D := A.toContinuousLinearMap
  have hd : HasFDerivAt (meshMap w) D x := by
    apply (D.hasFDerivAt.const_add c).congr_of_eventuallyEq
    filter_upwards [mem_interior_iff_mem_nhds.mp hg] with y hy
    exact ha y hy
  refine ⟨hd.differentiableAt, R, hr, ?_⟩
  rw [hd.fderiv]
  apply hslope S hs _ (c - b) ε
  intro y hy
  have h := meshVertexError hs.2.1 ht (fun z hz => (hl hz).1) he y hy
  rw [ha _ (subset_convexHull ℝ _ hy), dist_eq_norm] at h
  change ‖c - b + (A y - R y)‖ ≤ ε
  rw [sub_add_sub_comm]
  exact h

/-- The analytic step in P19. A contact-preserving site map with rigid approximations
on the parent cells has the required interpolation, with one universal loss factor. -/
theorem meshConstruction :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ α T C : ℝ, ∀ (X : Finset Point) (w : Point → Point),
      (let P := latticePatch (6 * T + 2)
       Set.MapsTo w P X ∧
       (∀ z ∈ P, ∀ y ∈ star lattice z ∩ P, w y ∈ contacts α X (w z)) ∧
       ∀ F : Finset Point, unitCell F → (F : Set Point) ⊆ P →
         ∃ (R : OrthogonalMap) (b : Point), isRotation R ∧
           ∀ z ∈ F, dist (w z) (b + R z) ≤ C * α) →
      construction α T (K * C) X (meshMap w) := by
  obtain ⟨K, hk, hg⟩ := meshGradientControl
  refine ⟨K, hk, ?_⟩
  intro α T C X w hw
  obtain ⟨hm, hn, hp⟩ := hw
  refine ⟨?_, ?_, meshContinuousOn w _, ?_, ?_, ?_⟩
  · intro z hz
    rw [meshAtSites w hz.1]
    exact hm hz
  · intro z hz y hy
    rw [meshAtSites w hz.1, meshAtSites w hy.1.1]
    exact hn z hz y hy
  · intro z hz
    obtain ⟨S, hs, h⟩ := meshCover z
    obtain ⟨P, hu, hl, hsub, _⟩ := patchParent hs hz h
    exact ⟨P, hu, hl, hsub h⟩
  · intro F hu hl
    obtain ⟨R, b, hr, he⟩ := hp F hu hl
    refine ⟨(meshInterpolation w).2 F hu (fun _ h => (hl h).1), R, b, hr, ?_⟩
    intro z hz
    rw [meshAtSites w (hl hz).1, mul_assoc]
    exact (he z hz).trans (le_mul_of_one_le_left (dist_nonneg.trans (he z hz)) hk)
  simpa only [mul_assoc] using hg _ _ w hp

end Fcc
