import FccMesh
import FccExposure

/-! P38. Each occupied pair of mesh coordinates has two distinct deficient witnesses.
The two ray exits strengthen the unsigned line argument in FccDiscrete. -/

namespace Fcc

open scoped Classical RealInnerProductSpace

/-- Folding the line parameter at zero forces a frontier point on the specified ray. -/
private theorem rayExit {K : Set Point} {p v : Point} (hp : p ∈ K) (hv : v ≠ 0)
    (hb : BddAbove (dist p '' K)) :
    ∃ t : ℝ, 0 ≤ t ∧ p + t • v ∈ frontier K := by
  let f := fun t : ℝ => p + |t| • v
  have hf : Continuous f := continuous_const.add (continuous_id.abs.smul continuous_const)
  have h₀ : (f ⁻¹' K).Nonempty := ⟨0, by simpa [f] using hp⟩
  obtain ⟨b, hb⟩ := hb
  have hne : f ⁻¹' K ≠ Set.univ := by
    intro h
    let t := (b + 1) / ‖v‖
    have ht : f t ∈ K := Set.mem_preimage.mp (h.symm ▸ Set.mem_univ _)
    have hle : dist p (f t) ≤ b := hb (Set.mem_image_of_mem _ ht)
    rw [show f t = p + |t| • v from rfl, dist_self_add_right, norm_smul, Real.norm_eq_abs,
      abs_abs] at hle
    have htb := (mul_le_mul_of_nonneg_right (le_abs_self t) (norm_nonneg v)).trans hle
    rw [show t = (b + 1) / ‖v‖ from rfl, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)] at htb
    exact (lt_add_one b).not_ge htb
  obtain ⟨t, ht⟩ := nonempty_frontier_iff.mpr ⟨h₀, hne⟩
  exact ⟨|t|, abs_nonneg t, hf.frontier_preimage_subset K ht⟩

/-- If z overtakes x as a nearest centre, it projects strictly farther along the ray. -/
private theorem raySlope {p x z v : Point} {t : ℝ} (ht : 0 ≤ t)
    (hp : dist x p ^ 2 < dist z p ^ 2) (hq : dist z (p + t • v) ≤ dist x (p + t • v)) :
    ⟪x, v⟫ < ⟪z, v⟫ := by
  have hq' := pow_le_pow_left₀ dist_nonneg hq 2
  simp only [dist_eq_norm, norm_sub_sq_real, inner_add_right, real_inner_smul_right] at hp hq'
  by_contra! h
  linarith only [hp, hq', mul_le_mul_of_nonneg_left h ht]

/-- Translating the floor by an integer preserves both endpoints of the allowed range. -/
private theorem meshDistance {p z : Point} (i : Fin 3) (h : dist (z i) (p i) ≤ 1) :
    |gridIndex z i - gridIndex p i| ≤ 100 := by
  rw [Real.dist_eq, abs_le] at h
  unfold gridIndex
  have lo : ⌊100 * p i⌋ - 100 ≤ ⌊100 * z i⌋ := by
    rw [← Int.floor_sub_ofNat]
    exact Int.floor_mono (by linarith)
  have hi : ⌊100 * z i⌋ ≤ ⌊100 * p i⌋ + 100 := by
    rw [← Int.floor_add_ofNat]
    exact Int.floor_mono (by linarith)
  rw [abs_le]
  omega

/-- Projecting any occupied cell onto two coordinates leaves at least two witnesses. -/
theorem twoExits {α : ℝ} (ha : 0 < α) (hb : α < 1/10)
    {X : Finset Point} (hs : separated α X)
    (he : ∀ y ∈ frontier (ballUnion X), (∃ x ∈ X, dist x y = 1) ∧
      ∀ z ∈ X, 1 ≤ dist z y ∧ (dist z y = 1 → z ∈ deficient α X))
    {c : Fin 3 → ℤ} (hc : c ∈ gridCloud α X) (i j : Fin 3) :
    ∃ z w : Point, z ≠ w ∧ gridWitness (deficient α X) i j (c i) (c j) z ∧
      gridWitness (deficient α X) i j (c i) (c j) w := by
  obtain ⟨p, hp, rfl⟩ := hc
  obtain ⟨x, hx, hpx⟩ := Set.mem_iUnion₂.mp hp
  obtain ⟨hx, hfull⟩ := Finset.mem_sdiff.mp hx
  have hxp : dist x p < (1 - α) / 2 := by rw [dist_comm]; exact Metric.mem_ball.mp hpx
  have hpX : p ∈ ballUnion X := by
    refine Set.mem_iUnion₂.mpr ⟨x, hx, Metric.mem_closedBall.mpr ?_⟩
    rw [dist_comm]
    linarith only [hxp, ha]
  obtain ⟨k, hik, hjk⟩ := (show ∀ a b : Fin 3, ∃ r, a ≠ r ∧ b ≠ r by decide) i j
  let v : Point := EuclideanSpace.single k (1 : ℝ)
  have hv : v ≠ 0 := by
    intro hv
    have h : v k = 1 := PiLp.single_eq_same 2 k _
    simp [hv] at h
  have hbound := (isCompact_ballUnion X).bddAbove_image (f := dist p)
    (continuous_const.dist continuous_id).continuousOn
  obtain ⟨t, ht, hy⟩ := rayExit hpX hv hbound
  obtain ⟨u, hu, hy'⟩ := rayExit hpX (neg_ne_zero.mpr hv) hbound
  obtain ⟨⟨z, hz, hzy⟩, hout⟩ := he _ hy
  obtain ⟨⟨w, hw, hwy⟩, hout'⟩ := he _ hy'
  have hd := (hout z hz).2 hzy
  have hcoord (r : Fin 3) (hr : r ≠ k) :
      |gridIndex z r - gridIndex p r| ≤ 100 ∧ |gridIndex w r - gridIndex p r| ≤ 100 := by
    have hz' := (PiLp.dist_apply_le z _ r).trans hzy.le
    have hw' := (PiLp.dist_apply_le w _ r).trans hwy.le
    simp [v, EuclideanSpace.single, hr] at hz' hw'
    exact ⟨meshDistance r hz', meshDistance r hw'⟩
  refine ⟨z, w, ?_, ⟨hd, (hcoord i hik).1, (hcoord j hjk).1⟩,
    ⟨(hout' w hw).2 hwy, (hcoord i hik).2, (hcoord j hjk).2⟩⟩
  rintro rfl
  have hxz := hs x hx z hz (fun h => hfull (h.symm ▸ hd))
  have hzp : (1 - α) / 2 < dist z p := by
    linarith only [hxp, hxz, dist_triangle_right x z p]
  have hr : 0 ≤ (1 - α) / 2 := by linarith only [hb]
  have hnear := ((sq_lt_sq₀ dist_nonneg hr).mpr hxp).trans ((sq_lt_sq₀ hr dist_nonneg).mpr hzp)
  have hplus := raySlope ht hnear (hzy.le.trans (hout x hx).1)
  have hminus := raySlope hu hnear (hwy.le.trans (hout' x hx).1)
  rw [inner_neg_right, inner_neg_right, neg_lt_neg_iff] at hminus
  exact hplus.asymm hminus

end Fcc
