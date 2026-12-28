module

public import FccEstimates

/-!
P04. Disjoint open balls bound every finite subcollection, so no countability assumption
is needed. A dyadic partition of an arbitrary finite subsum gives the uniform tail estimate.
Compare Tau Ceti's `packingNumber_le_of_subset_closedBall` for a general packing number bound.
-/

public section

open MeasureTheory Metric

namespace Fcc

/-- Every finite sample in the closed ball has disjoint open balls of radius 9/20. -/
private theorem packing_finset {Y : Set Point} (hY : spaced Y) (z : Point)
    {t : ℝ} (ht : 0 ≤ 1 + t) (s : Finset Point) (hs : ↑s ⊆ Y ∩ closedBall z t) :
    (s.card : ℝ) ≤ ((9 / 20 : ℝ) ^ 3)⁻¹ * (1 + t) ^ 3 := by
  have hd : (↑s : Set Point).PairwiseDisjoint (fun x => ball x (9 / 20)) := by
    intro x hx y hy hxy
    exact ball_disjoint_ball (by linarith [hY x (hs hx).1 y (hs hy).1 hxy])
  have hu : (⋃ x ∈ s, ball x (9 / 20)) ⊆ closedBall z (1 + t) := by
    intro y hy
    obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.mp hy
    have hxz := mem_closedBall.mp (hs hx).2
    exact mem_closedBall.mpr (by linarith [mem_ball.mp hyx, dist_triangle y x z])
  have h := measureReal_mono (μ := volume) hu (isCompact_closedBall z _).measure_lt_top.ne
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_ne_top), Measure.addHaar_real_closedBall volume z ht] at h
  simp_rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball volume _ (9 / 20),
    Measure.addHaar_real_closedBall volume _ (by norm_num : (0 : ℝ) ≤ 9 / 20),
    finrank_euclideanSpace_fin, Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at h
  have hv : 0 < volume.real (ball (0 : Point) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_ne_top
  rw [le_inv_mul_iff₀ (by norm_num), mul_comm]
  exact (mul_le_mul_iff_left₀ hv).mp h

/-- A finite sample in one annulus, with no requirement that either edge be excluded. -/
private theorem packing_annulus {Y : Set Point} (hY : spaced Y) (z : Point)
    {γ R : ℝ} (hγ : 0 ≤ γ) (hR : 1 ≤ R) (s : Finset Point)
    (hs : ∀ x ∈ s, x ∈ Y ∧ R ≤ dist x z ∧ dist x z ≤ 2 * R) :
    (∑ x ∈ s, dist x z ^ (-γ)) ≤ ((9 / 20 : ℝ) ^ 3)⁻¹ * 3 ^ 3 * R ^ (3 - γ) := by
  have hR' : 0 < R := by linarith
  have hc := packing_finset hY z (t := 2 * R) (by positivity) s
    (fun x hx => ⟨(hs x hx).1, mem_closedBall.mpr (hs x hx).2.2⟩)
  calc
    _ ≤ (s.card : ℝ) * R ^ (-γ) := by
      rw [← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ (fun x hx =>
        Real.rpow_le_rpow_of_nonpos hR' (hs x hx).2.1 (neg_nonpos.mpr hγ))
    _ ≤ ((9 / 20 : ℝ) ^ 3)⁻¹ * (3 * R) ^ 3 * R ^ (-γ) := by
      apply mul_le_mul_of_nonneg_right (hc.trans _) (by positivity)
      gcongr
      linarith
    _ = _ := by
      rw [sub_eq_add_neg, Real.rpow_add hR', Real.rpow_ofNat]
      ring

/-- Group an arbitrary subsum by the index of the half-open dyadic annulus. -/
private theorem packing_subsum {Y : Set Point} (hY : spaced Y) (z : Point)
    {γ T : ℝ} (hγ : 3 < γ) (hT : 1 ≤ T)
    (s : Finset {x : Point // x ∈ Y ∧ T ≤ dist x z}) :
    (∑ x ∈ s, dist x.val z ^ (-γ)) ≤
      ((9 / 20 : ℝ) ^ 3)⁻¹ * 3 ^ 3 * (1 - (2 : ℝ) ^ (3 - γ))⁻¹ * T ^ (3 - γ) := by
  have hT' : 0 < T := by linarith
  have hex (x : {x : Point // x ∈ Y ∧ T ≤ dist x z}) :=
    exists_nat_pow_near ((one_le_div hT').mpr x.property.2) (by norm_num : (1 : ℝ) < 2)
  choose k hk using hex
  have hq := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (sub_neg.mpr hγ)
  have hg := (hasSum_geometric_of_lt_one (by positivity) hq).mul_left
    (((9 / 20 : ℝ) ^ 3)⁻¹ * 3 ^ 3 * T ^ (3 - γ))
  have hsum := hg.summable.sum_le_tsum (s.image k) (fun n _ => by positivity)
  rw [hg.tsum_eq, mul_right_comm _ (T ^ (3 - γ))] at hsum
  rw [← Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem k hx)]
  refine le_trans (Finset.sum_le_sum ?_) hsum
  intro n _
  let a := s.filter fun x => k x = n
  have hR : 1 ≤ (2 : ℝ) ^ n * T := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) hT
  have ha := packing_annulus hY z (by linarith : 0 ≤ γ) hR (a.image Subtype.val) (by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hy' := hk y
    rw [(Finset.mem_filter.mp hy).2, pow_succ'] at hy'
    refine ⟨y.property.1, (le_div_iff₀ hT').mp hy'.1, ?_⟩
    rw [← mul_assoc]
    exact ((div_lt_iff₀ hT').mp hy'.2).le)
  rw [Finset.sum_image Subtype.val_injective.injOn] at ha
  refine ha.trans_eq ?_
  rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 ^ n) hT'.le,
    ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (n : ℝ),
    Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- P04. Cubic local counts and uniform inverse-power tails for all spaced subsets. -/
theorem packingProof : packingClaim := by
  constructor
  · refine ⟨((9 / 20 : ℝ) ^ 3)⁻¹, by norm_num, ?_⟩
    intro Y hY z t ht
    have h := packing_finset hY z (t := t) (by positivity)
    have hf : (Y ∩ closedBall z t).Finite := by
      by_contra hinf
      obtain ⟨n, hn⟩ := exists_nat_gt (((9 / 20 : ℝ) ^ 3)⁻¹ * (1 + t) ^ 3)
      obtain ⟨s, hs, rfl⟩ := Set.Infinite.exists_subset_card_eq hinf n
      exact hn.not_ge (h s hs)
    refine ⟨hf, ?_⟩
    rw [Set.ncard_eq_toFinset_card _ hf]
    exact h hf.toFinset hf.coe_toFinset.subset
  · intro γ hγ
    have hq := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (sub_neg.mpr hγ)
    refine ⟨((9 / 20 : ℝ) ^ 3)⁻¹ * 3 ^ 3 * (1 - (2 : ℝ) ^ (3 - γ))⁻¹, ?_, ?_⟩
    · have : 0 < 1 - (2 : ℝ) ^ (3 - γ) := sub_pos.mpr hq
      positivity
    intro Y hY z T hT f
    have h := packing_subsum hY z hγ hT
    have hf : 0 ≤ f := fun x => Real.rpow_nonneg dist_nonneg _
    exact ⟨summable_of_sum_le hf h, Real.tsum_le_of_sum_le hf h⟩

end Fcc
