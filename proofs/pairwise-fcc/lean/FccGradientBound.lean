module

public import FccChordUniform

/-! Uniform operator control from affine nodal errors on a mesh simplex. -/

public section

open Finset

namespace Fcc

/-- The sum of the norms of the linear barycentric coordinates controls the slope. -/
private theorem affineSlopeBound {S : Finset Point} (hs : fullSimplex S) :
    ∃ K : ℝ, ∀ (A : Point →L[ℝ] Point) (b : Point) (ε : ℝ),
      (∀ x ∈ S, ‖b + A x‖ ≤ ε) → ‖A‖ ≤ K * ε := by
  let L (i : S) := ((vertexBasis hs).coord i).linear.toContinuousLinearMap
  refine ⟨∑ i : S, ‖L i‖, ?_⟩
  intro A b ε hb
  obtain ⟨u, hu⟩ := card_pos.mp (by rw [hs.1]; decide : 0 < S.card)
  have hε := (norm_nonneg _).trans (hb u hu)
  let w (x : Point) := b + A x
  have he : simplexSlope hs w = A.toLinearMap :=
    simplexGradient hs w b A.toLinearMap (fun _ _ => rfl)
  refine A.opNorm_le_bound (by positivity) fun x => ?_
  have hx := LinearMap.congr_fun he x
  simp only [simplexSlope, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply,
    LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe] at hx
  rw [← hx, sum_mul, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_smul, mul_right_comm]
  exact mul_le_mul ((L i).le_opNorm x) (hb i i.property) (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- One constant works for every mesh simplex, including those meeting an octahedral centre. -/
theorem meshSlopeBound :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ S, meshSimplex S → ∀ (A : Point →L[ℝ] Point) (b : Point) (ε : ℝ),
      (∀ x ∈ S, ‖b + A x‖ ≤ ε) → ‖A‖ ≤ K * ε := by
  classical
  let F := gridFinite 1 zero_le_one
  let I := F.toFinset.powerset.filter meshSimplex
  have hg (S) (h : S ∈ I) := affineSlopeBound (meshFull (mem_filter.mp h).2)
  choose! C hc using hg
  obtain ⟨M, hM⟩ := (I.finite_toSet.image C).bddAbove
  refine ⟨max 1 M, le_max_left _ _, ?_⟩
  intro S hs A b ε hb
  obtain ⟨a, ha, hl⟩ := meshAnchor hs
  have hε := (norm_nonneg _).trans (hb a ha)
  have hi : shifted a S ∈ I := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, shiftedMesh hs hl⟩
    intro x hx
    refine F.mem_toFinset.mpr ⟨(shiftedMesh hs hl).2.1 hx, ?_⟩
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
    exact meshDiameter hs hy ha
  refine le_trans (hc _ hi A (b + A a) ε ?_)
    (mul_le_mul_of_nonneg_right ((hM (Set.mem_image_of_mem C hi)).trans (le_max_right _ _)) hε)
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
  rw [map_sub, add_assoc, add_sub_cancel]
  exact hb y hy

private theorem crossWeights {y : Point} (hy : y ∈ gridNodes) (ho : y ∉ lattice) :
    ∑ _z ∈ crossCell y, (6 : ℝ)⁻¹ = 1 := by
  rw [sum_const, (crossSpec hy ho).1, ← Nat.cast_smul_eq_nsmul ℝ]
  norm_num

/-- The hull of every simplex meeting the ball lies in the hull of a parent cell
whose sites all belong to the enlarged lattice patch. -/
theorem patchParent {S : Finset Point} (hs : meshSimplex S) {r : ℝ} {x : Point}
    (hx : x ∈ Metric.ball (0 : Point) r) (hsx : x ∈ convexHull ℝ (S : Set Point)) :
    ∃ P : Finset Point, unitCell P ∧ (P : Set Point) ⊆ latticePatch (r + 2) ∧
      convexHull ℝ (S : Set Point) ⊆ convexHull ℝ (P : Set Point) ∧
      ∀ y ∈ S, y ∈ P ∨ y ∉ lattice ∧ P = crossCell y := by
  obtain ⟨P, hp, hl, ht⟩ := meshParent hs
  refine ⟨P, hp, ?_, ?_, ht⟩
  · intro y hy
    refine ⟨hl hy, Metric.mem_ball.mpr ?_⟩
    have h := parentNear hp hs ht y hy x hsx
    have h₂ : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt two_pos.le]
    linarith [Metric.mem_ball.mp hx, dist_triangle y x 0]
  apply convexHull_min _ (convex_convexHull _ _)
  intro y hy
  rcases ht y hy with hp' | ⟨ho, rfl⟩
  · exact subset_convexHull ℝ _ hp'
  have hn := hs.2.1 hy
  refine mem_convexHull'.mpr ⟨fun _ => (6 : ℝ)⁻¹, fun _ _ => by norm_num,
    crossWeights hn ho, ?_⟩
  rw [← smul_sum, crossMean hn ho]

/-- Averaging at an auxiliary vertex preserves a common bound on the affine error. -/
private theorem crossError {w : Point → Point} {y : Point}
    (hy : y ∈ gridNodes) (ho : y ∉ lattice) {R : OrthogonalMap} {b : Point} {ε : ℝ}
    (he : ∀ x ∈ crossCell y, dist (w x) (b + R x) ≤ ε) :
    dist (nodeField w y) (b + R y) ≤ ε := by
  have hm : (6 : ℝ)⁻¹ • ∑ z ∈ crossCell y, (b + R z) = b + R y := by
    have h := affineOnHull _ b R.toLinearEquiv.toLinearMap (fun z => b + R z)
      (fun _ _ => rfl) _ (crossWeights hy ho)
    rw [← smul_sum, ← smul_sum, crossMean hy ho] at h
    exact h
  rw [nodeField, ite_eq_right ho, ← hm, dist_eq_norm, ← smul_sub, ← sum_sub_distrib,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 6⁻¹)]
  have h := norm_sum_le_of_le (crossCell y)
    (f := fun z => w z - (b + R z)) (n := fun _ => ε)
    (fun z hz => by rw [← dist_eq_norm]; exact he z hz)
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 6⁻¹)).trans ?_
  rw [sum_const, (crossSpec hy ho).1, ← Nat.cast_smul_eq_nsmul ℝ]
  norm_num
  linarith

/-- Lift a rigid approximation on a parent cell to its nodes. -/
theorem meshVertexError {w : Point → Point} {P S : Finset Point} (hs : (S : Set Point) ⊆ gridNodes)
    (ht : ∀ y ∈ S, y ∈ P ∨ y ∉ lattice ∧ P = crossCell y) (hl : (P : Set Point) ⊆ lattice)
    {R : OrthogonalMap} {b : Point} {ε : ℝ} (he : ∀ x ∈ P, dist (w x) (b + R x) ≤ ε) :
    ∀ y ∈ S, dist (meshMap w y) (b + R y) ≤ ε := by
  intro y hy
  rcases ht y hy with hp | ⟨ho, rfl⟩
  · rw [meshAtSites w (hl hp)]
    exact he y hp
  have hn := hs hy
  rw [meshValue w y hn]
  exact crossError hn ho he

end Fcc
