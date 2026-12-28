module

public import FccCharts
public import FccOverlap
import FccFrame
import FccTransport
import FccType
import FccShellProof
import FccGrid
import Mathlib.Analysis.InnerProductSpace.NormDet

/-!
P17. A cubic star in a layered packing has three upper neighbors forming
a unit tetrahedron with its center. Their integer span gives the same
labeling at every adjacent cubic site. The fixed patch transfers this
ideal statement to simultaneous descriptions of the contact stars.
-/

public section

namespace Fcc

private theorem cubic_height {x : Point} {k : ℤ} (hx : ‖x‖ ≤ 1)
    (he : x 2 = k * Real.sqrt (2 / 3)) : -1 ≤ k ∧ k ≤ 1 := by
  have hm := (PiLp.norm_apply_le x 2).trans hx
  rw [he, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hm
  have hh : (1 : ℝ) / 2 < Real.sqrt (2 / 3) :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hk : |(k : ℝ)| < 2 :=
    lt_of_mul_lt_mul_right (hm.trans_lt (by linarith : (1 : ℝ) < 2 * Real.sqrt (2 / 3)))
      (Real.sqrt_nonneg _)
  have hk' : |k| < 2 := by exact_mod_cast hk
  obtain ⟨h₁, h₂⟩ := abs_lt.mp hk'
  omega

private def layerDirection (σ : ℤ → Fin 3) : ℤ :=
  if σ 1 = 1 then 1 else -1

private theorem cubic_shift {σ : ℤ → Fin 3} (hs : stacking σ)
    (h₀ : layerH σ 0 = 0) {k l : ℤ} (hk : -1 ≤ k ∧ k ≤ 1)
    (hh : layerH σ k = 0) (hl : -1 ≤ l ∧ l ≤ 1) :
    ∃ w : ℤ, (σ k).val + layerDirection σ * l = (σ (k + l)).val + 3 * w := by
  refine ⟨((σ k).val + layerDirection σ * l - (σ (k + l)).val) / 3, ?_⟩
  have h := hs.1
  have h₁ := hs.2 (-2)
  have h₂ := hs.2 (-1)
  have h₃ := hs.2 0
  have h₄ := hs.2 1
  simp only [layerH, ite_eq_right_iff, one_ne_zero, imp_false] at h₀ hh
  obtain ⟨hk, hk'⟩ := hk
  obtain ⟨hl, hl'⟩ := hl
  unfold layerDirection
  interval_cases k <;> interval_cases l <;>
    norm_num at h₀ hh h₁ h₂ h₃ h₄ ⊢ <;> split_ifs <;> omega

/-- The three upper neighbors in the two possible orientations of a cubic star. -/
@[expose] noncomputable def cubicVertex (d : ℤ) (i : Fin 3) : Point :=
  WithLp.toLp 2 ![(d : ℝ) * ![1 / 2, -1 / 2, 0] i,
    Real.sqrt 3 * d * ![1 / 6, 1 / 6, -1 / 3] i, Real.sqrt (2 / 3)]

/-- The origin and the upper neighbors form a unit tetrahedron. -/
theorem cubicVertexGram {d : ℤ} (hd : d = 1 ∨ d = -1) (i j : Fin 3) :
    inner ℝ (cubicVertex d i) (cubicVertex d j) = if i = j then 1 else 1 / 2 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ht : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)] at ht
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  rcases hd with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
    norm_num [cubicVertex] <;> linarith

/-- Match the primitive FCC basis to the three upper neighbors of a cubic site. -/
theorem cubicIsometry {d : ℤ} (hd : d = 1 ∨ d = -1) :
    ∃ Q : OrthogonalMap, ∀ i, Q (overlapBasis i) = cubicVertex d i := by
  apply overlapGram
  intro i j
  rw [cubicVertexGram hd,
    real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
    (overlapBasis_unit i).2, (overlapBasis_unit j).2, ← dist_eq_norm]
  split
  · subst i
    norm_num
  · rename_i hn
    norm_num [overlapBasis_dist i j hn]

private theorem add_tetrahedron {σ : ℤ → Fin 3} {k w d : ℤ} (i j : ℤ) (a : Fin 3 → ℤ)
    (hw : (σ k).val + d * (∑ n, a n) = (σ (k + ∑ n, a n)).val + 3 * w) :
    layerPoint σ k i j + (∑ n, a n • cubicVertex d n) =
      layerPoint σ (k + ∑ n, a n) (i + w - d * a 1) (j + w - d * a 2) := by
  rw [Fin.sum_univ_three] at hw
  have hw' : ((σ k).val : ℝ) + d * ((a 0 : ℝ) + a 1 + a 2) =
      ((σ (k + (a 0 + a 1 + a 2))).val : ℝ) + 3 * w := by exact_mod_cast hw
  apply PiLp.ext
  intro n
  fin_cases n <;> simp [layerPoint, cubicVertex, Fin.sum_univ_three, ← Int.cast_smul_eq_zsmul ℝ]
  · linear_combination hw' / 2
  · linear_combination Real.sqrt 3 * hw' / 6
  · ring

private theorem cubic_mem {σ : ℤ → Fin 3} (hs : stacking σ)
    (h₀ : layerH σ 0 = 0) {k : ℤ} (hk : -1 ≤ k ∧ k ≤ 1)
    (hh : layerH σ k = 0) (i j : ℤ)
    {Q : OrthogonalMap} (hq : ∀ n, Q (overlapBasis n) = cubicVertex (layerDirection σ) n)
    {v : Point} (hv : v ∈ lattice) (hn : ‖v‖ ≤ 1) :
    layerPoint σ k i j + Q v ∈ barlow σ := by
  obtain ⟨a, rfl⟩ := overlapIntegral hv
  have hq' : Q (∑ n, a n • overlapBasis n) =
      ∑ n, a n • cubicVertex (layerDirection σ) n := by
    simp only [map_sum, map_zsmul, hq]
  have hl : ‖∑ n, a n • cubicVertex (layerDirection σ) n‖ ≤ 1 := by
    rwa [← hq', Q.norm_map]
  have hz := cubic_height (k := ∑ n, a n) hl (by
    simp [cubicVertex, Fin.sum_univ_three, ← Int.cast_smul_eq_zsmul ℝ]
    ring)
  obtain ⟨w, hw⟩ := cubic_shift hs h₀ hk hh hz
  rw [hq']
  exact ⟨_, _, _, add_tetrahedron i j a hw⟩

private theorem star_bij_of_image {z : Point} {Y : Set Point} {Q : OrthogonalMap}
    (hc : (star Y z).ncard = 12) (hy : ∀ v ∈ star lattice 0, z + Q v ∈ Y) :
    Set.BijOn (fun v => z + Q v) (star lattice 0) (star Y z) := by
  let f := fun v => z + Q v
  have hi : Set.InjOn f (star lattice 0) := by
    intro v _ w _ h
    exact Q.injective (add_left_cancel h)
  have hm : f '' star lattice 0 ⊆ star Y z := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨hy _ hv, ?_⟩
    simpa [f] using hv.2
  have hn : (star lattice 0).ncard = 12 := by
    simpa only [star, dist_zero_right] using shellCount.2.2.1
  have he := Set.eq_of_subset_of_ncard_le hm (by rw [hc, ← hi.bijOn_image.ncard_eq, hn])
    (Set.finite_of_ncard_ne_zero (by rw [hc]; decide))
  exact he ▸ hi.bijOn_image

/-- One isometry labels the central cubic star and every cubic star in
the central layer and the two layers adjacent to it. -/
theorem cubicStars {σ : ℤ → Fin 3} (hs : stacking σ) (h₀ : layerH σ 0 = 0) :
    ∃ Q : OrthogonalMap, ∀ k i j : ℤ, -1 ≤ k → k ≤ 1 → layerH σ k = 0 →
      Set.BijOn (fun v => layerPoint σ k i j + Q v) (star lattice 0)
        (star (barlow σ) (layerPoint σ k i j)) := by
  obtain ⟨Q, hq⟩ := cubicIsometry (d := layerDirection σ) (by unfold layerDirection; split <;> simp)
  refine ⟨Q, fun k i j hk hk' hh => ?_⟩
  have hz : layerPoint σ k i j ∈ barlow σ := ⟨k, i, j, rfl⟩
  apply star_bij_of_image (barlowStarCard hs.2 hz)
  exact fun v hv => cubic_mem hs h₀ ⟨hk, hk'⟩ hh i j hq hv.1 (by simpa using hv.2.le)

private theorem proper_precomposition (R : OrthogonalMap) :
    ∃ J : OrthogonalMap, Set.BijOn J (star lattice 0) (star lattice 0) ∧
      isRotation (J.trans R) := by
  have hd : |LinearMap.det R.toLinearEquiv.toLinearMap| = 1 := by
    rw [← LinearMap.normDet_eq_abs_det]
    exact R.toLinearIsometry.normDet_eq_one
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hd with h | h
  · exact ⟨LinearIsometryEquiv.refl ℝ Point, Set.bijOn_id _, h⟩
  let J : OrthogonalMap := LinearIsometryEquiv.neg ℝ
  have hn {v : Point} (hv : v ∈ star lattice 0) : -v ∈ star lattice 0 := by
    have h0 : (0 : Point) ∈ lattice := ⟨0, by simp, by ext; simp [grid]⟩
    exact ⟨by simpa using sub_mem_lattice h0 hv.1, by simpa using hv.2⟩
  refine ⟨J, ⟨fun _ hv => hn hv, J.injective.injOn, fun v hv => ⟨-v, hn hv, neg_neg v⟩⟩, ?_⟩
  have he : J.toLinearEquiv.toLinearMap = (-1 : ℝ) • (LinearMap.id : Point →ₗ[ℝ] Point) := by
    ext x : 1
    change -x = (-1 : ℝ) • x
    simp
  change LinearMap.det (R.toLinearEquiv.toLinearMap ∘ₗ J.toLinearEquiv.toLinearMap) = 1
  rw [LinearMap.det_comp, he, LinearMap.det_smul, LinearMap.det_id, h, finrank_euclideanSpace_fin]
  norm_num

private theorem describe_at {α C : ℝ} {X : Finset Point} {x z : Point}
    {σ : ℤ → Fin 3} {u : Point → Point} {R Q J : OrthogonalMap}
    (hclose : dist (u z) (x + R z) ≤ C * α)
    (hu : ∀ w ∈ star (barlow σ) z, dist (u w) (x + R w) ≤ C * α)
    (hb : Set.BijOn u (star (barlow σ) z) (contacts α X (u z)))
    (hq : Set.BijOn (fun v => z + Q v) (star lattice 0) (star (barlow σ) z))
    (hj : Set.BijOn J (star lattice 0) (star lattice 0))
    (hr : isRotation (J.trans (Q.trans R))) :
    describes α (2 * C) X (u z) (J.trans (Q.trans R)) := by
  refine ⟨hr, _, hb.comp (hq.comp hj), ?_⟩
  intro v hv
  have h := hu _ (hq.mapsTo (hj.mapsTo hv))
  change dist (u (z + Q (J v))) (u z + R (Q (J v))) ≤ _
  apply (dist_triangle _ (x + R (z + Q (J v))) _).trans
  rw [map_add, ← add_assoc] at h ⊢
  rw [dist_add_right, dist_comm (x + R z)]
  linarith

private theorem patch_describes {α ε C : ℝ} {X : Finset Point} {x : Point}
    (hp : fixedPatch α ε C X x) (hhex : hexType α X x ≠ 1) :
    ∃ S, describes α (2 * C) X x S ∧
      ∀ y ∈ contacts α X x, hexType α X y ≠ 1 → describes α (2 * C) X y S := by
  obtain ⟨σ, P, u, _, R, hs, -, hx, -, hc, -, -, -, -, hb, hu, ht, -⟩ := hp
  have hzero : layerPoint σ 0 0 0 = 0 := by
    ext i
    fin_cases i <;> simp [layerPoint, hs.1]
  have htype (k i j : ℤ) (hn : ‖layerPoint σ k i j‖ ≤ 1)
      (hh : hexType α X (u (layerPoint σ k i j)) ≠ 1) : layerH σ k = 0 := by
    rw [ht k i j hn] at hh
    unfold layerH at hh ⊢
    split
    · rename_i h
      simp [h] at hh
    · rfl
  have h₀ := htype 0 0 0 (by simp [hzero]) (by rwa [hzero, hx])
  obtain ⟨Q, hq⟩ := cubicStars hs h₀
  obtain ⟨J, hj, hr⟩ := proper_precomposition (Q.trans R)
  have hmem {z} (hz : z ∈ barlow σ) (hn : ‖z‖ ≤ 2) : z ∈ P :=
    hc ⟨hz, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith)⟩
  have hdesc (z) (hz : z ∈ barlow σ) (hn : ‖z‖ ≤ 1) (hh : hexType α X (u z) ≠ 1) :
      describes α (2 * C) X (u z) (J.trans (Q.trans R)) := by
    have hpz := hmem hz (by linarith)
    refine describe_at (σ := σ) (hu z hpz (by linarith)) ?_
      (hb z hpz (by linarith)) ?_ hj hr
    · intro w hw
      have hw' : ‖w‖ ≤ 2 := by
        have hd := dist_triangle w z 0
        rw [dist_zero_right, dist_zero_right, hw.2] at hd
        linarith
      exact hu w (hmem hw.1 hw') (by linarith)
    · obtain ⟨k, i, j, rfl⟩ := hz
      obtain ⟨hk, hk'⟩ := cubic_height (k := k) hn rfl
      exact hq _ _ _ hk hk' (htype k i j hn hh)
  have hz : (0 : Point) ∈ barlow σ := ⟨_, _, _, hzero.symm⟩
  refine ⟨J.trans (Q.trans R), hx ▸ hdesc 0 hz (by simp) (by rwa [hx]), ?_⟩
  rw [← hx]
  intro y hy hh
  obtain ⟨z, h, rfl⟩ := (hb 0 (hmem hz (by simp)) (by simp)).surjOn hy
  exact hdesc z h.1 (by simpa using h.2.le) hh

/-- P17 and P18. The fixed local patch supplies a path-independent frame transport. -/
theorem transportOfPatch (hp : patchClaim) : transportClaim := by
  obtain ⟨L, a, C, hl, ha, hc, hpatch⟩ := hp 1 zero_lt_one
  apply transportOfFrames
  apply frameSystemOfDescriptions
  refine ⟨L, a, 2 * C, hl, ha, by positivity, ?_⟩
  intro α hα hsmall X hsep
  have hgood {z} (hz : z ∈ X \ bad α L X) : z ∈ good α L X ∧ hexType α X z ≠ 1 := by
    obtain ⟨hz, hn⟩ := Finset.mem_sdiff.mp hz
    simpa [bad, hz] using hn
  intro G x hx
  obtain ⟨hg, hn⟩ := hgood hx
  obtain ⟨R, hr, hm⟩ := patch_describes ((hpatch α hα hsmall X hsep).1 x hg) hn
  exact ⟨R, hr, fun y hy hy' => hm y hy (hgood hy').2⟩

end Fcc

