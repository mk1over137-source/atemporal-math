module

public import FccPeriodChart

/-!
P42. Extend each exact map using its values on the three scaled coordinate axes.
The finite restriction argument follows FccSymmetry, with the target ball in the
crystal replacing the lattice shell. A single orthogonal map then occurs at
arbitrarily large radii.
-/

public section

open Filter Metric

namespace Fcc

private noncomputable def periodAxis (i : Fin 3) : Point :=
  Real.sqrt 2 • EuclideanSpace.basisFun (Fin 3) ℝ i

private theorem periodAxis_norm (i : Fin 3) : ‖periodAxis i‖ = Real.sqrt 2 := by
  rw [periodAxis, norm_smul, OrthonormalBasis.norm_eq_one, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_one]

private theorem periodAxis_in_lattice (i : Fin 3) : periodAxis i ∈ lattice := by
  refine ⟨Pi.single i 2, by simp [Pi.single_apply, even_two], ?_⟩
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  apply smul_right_injective Point hpos.ne'
  dsimp only [periodAxis]
  rw [smul_inv_smul₀ hpos.ne', ← mul_smul, Real.mul_self_sqrt two_pos.le]
  apply PiLp.ext
  intro j
  by_cases hj : j = i <;> simp [grid, EuclideanSpace.basisFun_apply, Pi.single_apply, hj]

private theorem periodAxis_mem {T : ℝ} (ht : 10 ≤ T) (i : Fin 3) :
    periodAxis i ∈ latticePatch T := by
  refine ⟨periodAxis_in_lattice i, mem_ball.mpr ?_⟩
  rw [dist_zero_right, periodAxis_norm]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem inner_of_exact {D : Set Point} (h0 : 0 ∈ D) {f : Point → Point}
    (he : ∀ z ∈ D, ∀ w ∈ D, dist (f z) (f w) = dist z w)
    {z w : Point} (hz : z ∈ D) (hw : w ∈ D) :
    inner ℝ (f z - f 0) (f w - f 0) = inner ℝ z w := by
  simp only [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
    sub_sub_sub_cancel_right, ← dist_eq_norm, he z hz 0 h0, he w hw 0 h0, he z hz w hw,
    dist_zero_right]

private theorem rigid_of_exact {D : Set Point} (h0 : 0 ∈ D) (ha : ∀ i, periodAxis i ∈ D)
    {f : Point → Point} (he : ∀ z ∈ D, ∀ w ∈ D, dist (f z) (f w) = dist z w) :
    ∃ R : OrthogonalMap, ∀ z ∈ D, f z = f 0 + R z := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let v := fun i => (Real.sqrt 2)⁻¹ • (f (periodAxis i) - f 0)
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hi (i : Fin 3) (z : Point) (hz : z ∈ D) :
      inner ℝ (v i) (f z - f 0) = inner ℝ (b i) z := by
    unfold v
    rw [real_inner_smul_left, inner_of_exact h0 he (ha i) hz,
      periodAxis, real_inner_smul_left, inv_mul_cancel_left₀ hpos.ne']
  have hv : Orthonormal ℝ v := by
    apply orthonormal_iff_ite.mpr
    intro i j
    change inner ℝ (v i) ((Real.sqrt 2)⁻¹ • (f (periodAxis j) - f 0)) = _
    rw [real_inner_smul_right, hi i _ (ha j), periodAxis, real_inner_smul_right,
      inv_mul_cancel_left₀ hpos.ne']
    exact orthonormal_iff_ite.mp b.orthonormal i j
  have hs := hv.linearIndependent.span_eq_top_of_card_eq_finrank
    (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
  let b' := OrthonormalBasis.mk hv hs.ge
  refine ⟨b.equiv b' (Equiv.refl _), fun z hz => ?_⟩
  rw [add_comm, ← sub_eq_iff_eq_add, OrthonormalBasis.equiv_apply]
  refine (b'.sum_repr (f z - f 0)).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply]
  have hb : b' i = v i := congrFun (OrthonormalBasis.coe_mk hv hs.ge) i
  rw [hb, hi i z hz, Equiv.refl_apply, hb]

private theorem finite_candidates {P : Set Point} {x : Point}
    (hf : (P ∩ closedBall x (Real.sqrt 2)).Finite) :
    {R : OrthogonalMap | ∀ i, x + R (periodAxis i) ∈ P}.Finite := by
  let table := fun (R : OrthogonalMap) i => x + R (periodAxis i)
  let S := P ∩ closedBall x (Real.sqrt 2)
  have hall : {g : Fin 3 → Point | ∀ i, g i ∈ S}.Finite :=
    Set.Finite.pi' (t := fun _ => S) fun _ => hf
  refine Set.Finite.of_injOn (f := table) ?_ ?_ hall
  · intro R hR i
    refine ⟨hR i, mem_closedBall.mpr ?_⟩
    simp only [table, dist_eq_norm, add_sub_cancel_left, R.norm_map, periodAxis_norm, le_refl]
  · intro R _ Q _ he
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    have hb (i : Fin 3) : R (b i) = Q (b i) := by
      apply smul_right_injective Point (Real.sqrt_pos.mpr two_pos).ne'
      simpa only [table, periodAxis, map_smul, add_right_inj] using congrFun he i
    apply LinearIsometryEquiv.ext
    intro z
    rw [← b.sum_repr z, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, hb i]

private theorem quiet_rigid_patch (hc : chartClaim) {P : Set Point} {α L : ℝ}
    (hq : quietCopies P α L) {x : Point} (hx : x ∈ P) {T : ℝ} (ht : 10 ≤ T) :
    ∃ R : OrthogonalMap, Set.MapsTo (fun z => x + R z) (latticePatch T) P ∧
      P ∩ closedBall x (T / 4) ⊆ (fun z => x + R z) '' latticePatch T := by
  obtain ⟨f, h0, hf, he, hs⟩ := quiet_exact_patch hc hq hx ht
  have hz : 0 ∈ latticePatch T := by
    have h := periodAxis_in_lattice 0
    exact ⟨by simpa using sub_mem_lattice h h, mem_ball.mpr (by rw [dist_self]; linarith)⟩
  obtain ⟨R, hR⟩ := rigid_of_exact hz (periodAxis_mem ht) he
  rw [h0] at hR
  refine ⟨R, fun z h => by simpa only [hR z h] using hf h, ?_⟩
  intro y hy
  obtain ⟨z, h, rfl⟩ := hs hy
  exact ⟨z, h, (hR z h).symm⟩

/-- In a set admitting quiet copies, every root serves as centre of a global
orthogonal image of the FCC lattice. -/
theorem quiet_rigid (hc : chartClaim) {P : Set Point} {α L : ℝ}
    (hq : quietCopies P α L) {x : Point} (hx : x ∈ P) :
    ∃ R : OrthogonalMap, P = (fun z => x + R z) '' lattice := by
  let S := {R : OrthogonalMap | ∀ i, x + R (periodAxis i) ∈ P}
  obtain ⟨_, _, hpack⟩ := packingProof.1
  have hf : S.Finite :=
    finite_candidates (hpack P (quietCopies_spaced hq) x _ (Real.sqrt_nonneg _)).1
  have he : ∀ᶠ T in atTop, ∃ R ∈ S, Set.MapsTo (fun z => x + R z) (latticePatch T) P ∧
      P ∩ closedBall x (T / 4) ⊆ (fun z => x + R z) '' latticePatch T := by
    filter_upwards [eventually_ge_atTop 10] with T ht
    obtain ⟨R, hR, hs⟩ := quiet_rigid_patch hc hq hx ht
    exact ⟨R, fun i => hR (periodAxis_mem ht i), hR, hs⟩
  obtain ⟨R, _, hR⟩ := (frequently_exists_finite hf).mp he.frequently
  refine ⟨R, Set.Subset.antisymm ?_ ?_⟩
  · intro y hy
    obtain ⟨T, ⟨_, hs⟩, ht⟩ :=
      (hR.and_eventually (eventually_ge_atTop (4 * dist y x))).exists
    obtain ⟨z, hz, h⟩ := hs ⟨hy, mem_closedBall.mpr (by linarith)⟩
    exact ⟨z, hz.1, h⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨T, ⟨hm, _⟩, ht⟩ :=
      (hR.and_eventually (eventually_gt_atTop (dist z 0))).exists
    exact hm ⟨hz, mem_ball.mpr ht⟩

end Fcc
