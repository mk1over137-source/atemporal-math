module

public import FccMeshData
import FccQuant
import FccSite
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-! P27. Improve the initial rigid approximation to a bound by the actual length
errors on the parent. Transfer the improvement to an interior gradient. -/

public section

open Finset Metric MeasureTheory

namespace Fcc

/-- P12 based at any orientation-preserving rigid motion. -/
private theorem cellRefit :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ (P : Finset Point) (u : Point → Point) (d : ℝ),
      unitCell P →
      (∃ (R : OrthogonalMap) (b : Point), isRotation R ∧ ∀ z ∈ P, dist (u z) (b + R z) ≤ ε) →
      (∀ i ∈ P, ∀ j ∈ P, dist i j = 1 → |dist (u i) (u j) - 1| ≤ Real.sqrt d) →
      ∃ (R : OrthogonalMap) (b : Point), isRotation R ∧
        ∀ z ∈ P, dist (u z) (b + R z) ≤ C * Real.sqrt d := by
  obtain ⟨ε, C, hε, hc, hf⟩ := cellProof
  refine ⟨ε, C, hε, hc, ?_⟩
  intro P u d hp h he
  obtain ⟨R, b, hr, hb⟩ := h
  let v (z : Point) := R.symm (u z - b)
  have hd (z y : Point) : dist (v z) y = dist (u z) (b + R y) := by
    rw [← R.dist_map, show R (v z) = u z - b from R.apply_symm_apply _,
      ← dist_sub_right (u z) (b + R y) b, add_sub_cancel_left]
  have hv (i j : Point) : dist (v i) (v j) = dist (u i) (u j) := by
    rw [show dist (v i) (v j) = _ from R.symm.dist_map (u i - b) (u j - b), dist_sub_right]
  obtain ⟨A, a, ha, hv'⟩ := (hf P hp).2 v (Real.sqrt d) (Real.sqrt_nonneg d)
    (fun z hz => (hd z z).le.trans (hb z hz))
    (fun i hi j hj hij => by rw [hv]; exact he i hi j hj hij)
  refine ⟨A.trans R, b + R a, rotation_trans ha hr, ?_⟩
  intro z hz
  have h' := hv' z hz
  rw [hd, map_add, ← add_assoc] at h'
  exact h'

/-- Controlling the unit edges starting within distance two of a point controls all
parent edges, and thus the local gradient, outside a fixed null set. -/
theorem parentGradient :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ {α T B : ℝ} {X : Finset Point} {u : Point → Point},
      construction α T B X u → B * α ≤ ε →
      ∀ᵐ z ∂volume.restrict (ball (0 : Point) (6 * T)), ∀ d : ℝ,
        (∀ i ∈ lattice, dist i z < 2 → ∀ j ∈ lattice, dist i j = 1 →
          |dist (u i) (u j) - 1| ≤ Real.sqrt d) →
        ∃ R : OrthogonalMap, isRotation R ∧
          ‖fderiv ℝ u z - R.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ K * Real.sqrt d := by
  obtain ⟨ε, C, hε, hc, hfit⟩ := cellRefit
  obtain ⟨L, hl, hslope⟩ := meshSlopeBound
  refine ⟨ε, L * C, hε, mul_pos (zero_lt_one.trans_le hl) hc, ?_⟩
  intro α T B X u h hsmall
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_meshInterior (6 * T)] with z hz hI
  obtain ⟨S, hs, hi⟩ := hI
  obtain ⟨P, hp, hP, _, ht⟩ := patchParent hs hz (interior_subset hi)
  intro d he
  have hnear (i : Point) (hi' : i ∈ P) : dist i z < 2 := by
    refine (parentNear hp hs ht _ hi' _ (interior_subset hi)).trans_lt ?_
    nlinarith [Real.sq_sqrt two_pos.le]
  obtain ⟨R₀, b₀, hr₀, he₀⟩ := (h.2.2.2.2.1 P hp hP).2
  obtain ⟨R, b, hr, hb⟩ := hfit P u d hp
    ⟨R₀, b₀, hr₀, fun y hy => (he₀ y hy).trans hsmall⟩
    (fun i hi' j hj => he i (hP hi').1 (hnear i hi') j (hP hj).1)
  obtain ⟨⟨A, c, ha⟩, hn⟩ := constructionPiece h hs hz (interior_subset hi)
  have hd : HasFDerivAt u A.toContinuousLinearMap z := by
    apply (A.toContinuousLinearMap.hasFDerivAt.const_add c).congr_of_eventuallyEq
    filter_upwards [mem_interior_iff_mem_nhds.mp hi] with y hy
    exact ha y hy
  refine ⟨R, hr, ?_⟩
  rw [hd.fderiv, mul_assoc]
  apply hslope S hs _ (c - b)
  intro y hy
  have hy' := meshVertexError hs.2.1 ht (fun _ h' => (hP h').1) hb y hy
  rw [meshValue u y (hs.2.1 hy), hn y hy, ha _ (subset_convexHull ℝ _ hy),
    dist_eq_norm] at hy'
  change ‖c - b + (A y - R y)‖ ≤ _
  rw [sub_add_sub_comm]
  exact hy'

end Fcc
