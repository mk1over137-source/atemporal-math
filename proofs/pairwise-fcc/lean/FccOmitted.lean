module

public import FccEstimates
import FccExposure
import FccPacking
import FccSeries
import FccTail

/-!
P34. The same majorant bounds both omitted tails. Sum it by choosing a nearest
bad site and using the fifth-power packing estimate at each such site.
-/

public section

namespace Fcc

/-- P04 also controls an injectively indexed subfamily with smaller nonnegative terms. -/
private theorem sampledTail (n : ℕ) (hn : 3 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y : Set Point), spaced Y → ∀ (z : Point) (T : ℝ), 1 ≤ T →
      ∀ {ι : Type} (p : ι → Point), Function.Injective p → (∀ i, p i ∈ Y ∧ T ≤ dist (p i) z) →
      ∀ b : ℝ, 0 ≤ b → ∀ f : ι → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ b * (dist (p i) z ^ n)⁻¹) →
      (∑' i, f i) ≤ C * b * (T ^ (n - 3))⁻¹ := by
  obtain ⟨C, hC, hpack⟩ := packingProof.2 n (by exact_mod_cast hn)
  refine ⟨C, hC, ?_⟩
  intro Y hY z T hT ι p hp hmem b hb f hf
  let A := {x : Point // x ∈ Y ∧ T ≤ dist x z}
  let e : ι → A := fun i => ⟨p i, hmem i⟩
  have he : Function.Injective e := fun _ _ h => hp (congrArg Subtype.val h)
  let g : A → ℝ := fun x => (dist x.val z ^ n)⁻¹
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have heq : 3 - (n : ℝ) = -((n - 3 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn.le, Nat.cast_ofNat, neg_sub]
  have hg : Summable g ∧ (∑' i, g i) ≤ C * (T ^ (n - 3))⁻¹ := by
    simpa only [g, heq, Real.rpow_neg dist_nonneg, Real.rpow_neg hT0, Real.rpow_natCast]
      using hpack Y hY z T hT
  have hm := hg.1.mul_left b
  have hmajor : ∀ i, f i ≤ b * g (e i) := fun i => (hf i).2
  have hfs : Summable f := .of_nonneg_of_le (fun i => (hf i).1) hmajor (hm.comp_injective he)
  refine (Summable.tsum_le_tsum_of_inj e he (fun i _ => ?_) hmajor hfs hm).trans ?_
  · exact mul_nonneg hb (inv_nonneg.mpr (pow_nonneg dist_nonneg _))
  rw [hg.1.tsum_mul_left, mul_comm C b, mul_assoc]
  exact mul_le_mul_of_nonneg_left hg.2 hb

/-- At a deep centre the physical cutoff exceeds q and is at least half the chart radius. -/
private theorem deep_cutoff {δ R : ℝ} (hδ : δ ≤ 1 / 20) (hR : 2 ≤ R) :
    Real.sqrt (7 / 2) < (1 - δ) * R ∧ R / 2 ≤ (1 - δ) * R := by
  have h : 19 / 20 * R ≤ (1 - δ) * R :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hq : Real.sqrt (7 / 2) < 19 / 10 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  constructor <;> linarith

/-- A common fifth-power majorant, constant on the collar. -/
private noncomputable def tailWeight (R : ℝ) : ℝ := (max 1 (R / 2) ^ 5)⁻¹

/-- Use the smaller radius T for both the actual sum and the ideal indicator series. -/
private theorem omitted_per_site :
    ∃ A : ℝ, 0 < A ∧ ∀ α : ℝ, 0 ≤ α → ∀ V : ℝ → ℝ,
      (∀ r : ℝ, Real.sqrt (7 / 2) ≤ r → |V r| ≤ α * (r ^ 8)⁻¹) →
      ∀ δ : ℝ, δ ≤ 1 / 20 → ∀ X : Finset Point, spaced X → ∀ (x : Point) (R : ℝ),
        tailCost V X x δ R ≤ A * α * tailWeight R := by
  obtain ⟨C, hC, hpack⟩ := sampledTail 8 (by decide)
  refine ⟨C + C, by positivity, ?_⟩
  intro α hα V hV δ hδ X hX x R
  let q := Real.sqrt (7 / 2)
  let T := max 1 (R / 2)
  have hT : 1 ≤ T := le_max_left _ _
  have hq : 1 ≤ q := Real.one_le_sqrt.mpr (by norm_num)
  let S := X.filter fun y => if R < 2 then q < dist x y else (1 - δ) * R ≤ dist x y
  have hs (y : S) : q ≤ dist y.val x ∧ T ≤ dist y.val x := by
    have h := (Finset.mem_filter.mp y.property).2
    rw [dist_comm]
    split at h
    · exact ⟨h.le, max_le (hq.trans h.le) (by linarith)⟩
    · rename_i hd
      obtain ⟨h₁, h₂⟩ := deep_cutoff hδ (le_of_not_gt hd)
      exact ⟨h₁.le.trans h, max_le (by linarith) (h₂.trans h)⟩
  let U := {v : Vec | (if R < 2 then q else R) < ‖v.val‖}
  have hu (v : U) : q ≤ ‖v.val.val‖ ∧ T ≤ ‖v.val.val‖ := by
    have h : (if R < 2 then q else R) < ‖v.val.val‖ := v.property
    have : q ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    split at h <;> exact ⟨by linarith, max_le (by linarith) (by linarith)⟩
  rw [add_mul, add_mul]
  apply add_le_add
  · rw [← Finset.tsum_subtype]
    refine hpack X hX x T hT (fun y : S => y.val) Subtype.val_injective
      (fun y => ⟨(Finset.mem_filter.mp y.property).1, (hs y).2⟩) α hα _ ?_
    intro y
    rw [dist_comm x]
    exact ⟨abs_nonneg _, hV _ (hs y).1⟩
  · have hi : Function.Injective (fun v : U => v.val.val) :=
      Subtype.val_injective.comp Subtype.val_injective
    have h := hpack lattice latticeSpaced 0 T hT _ hi (fun v => ⟨v.val.property.1,
      by simpa only [dist_zero_right] using (hu v).2⟩) α hα (fun v => |V ‖v.val.val‖|)
      (fun v => ⟨abs_nonneg _, by rw [dist_zero_right]; exact hV _ (hu v).1⟩)
    rw [tsum_subtype U (fun v => |V ‖v.val‖|)] at h
    simp only [Set.indicator_apply, U, Set.mem_ofPred_eq] at h
    exact h

/-- Count the collar at radius 20000. The fifth-power tail uses that same radius. -/
private theorem weight_sum :
    ∃ B : ℝ, 0 < B ∧ ∀ X : Finset Point, spaced X → ∀ z : Point,
      (∑ x ∈ X, tailWeight (dist x z / 10000)) ≤ B := by
  obtain ⟨H, hH, hball⟩ := packingProof.1
  obtain ⟨K, hK, hpack⟩ := sampledTail 5 (by decide)
  refine ⟨H * (1 + 20000) ^ 3 + K * 20000 ^ 3, by positivity, ?_⟩
  intro X hX z
  let p := fun x => dist x z ≤ 20000
  rw [← Finset.sum_filter_add_sum_filter_not X p]
  apply add_le_add
  · have hb := (hball X hX z 20000 (by norm_num)).2
    rw [← show (X.filter p : Set Point) = ↑X ∩ Metric.closedBall z 20000 from
      Finset.coe_filter _ _, Set.ncard_coe_finset] at hb
    refine (Finset.sum_le_card_nsmul _ _ 1 ?_).trans ?_
    · intro x _
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_max_left _ _))
    · simpa only [nsmul_eq_mul, mul_one] using hb
  · let S := X.filter fun x => ¬p x
    have hs (x : S) : 20000 ≤ dist x.val z :=
      le_of_not_ge (Finset.mem_filter.mp x.property).2
    rw [← Finset.tsum_subtype]
    have h := hpack X hX z 20000 (by norm_num) (fun x : S => x.val) Subtype.val_injective
      (fun x => ⟨(Finset.mem_filter.mp x.property).1, hs x⟩) (20000 ^ 5) (by positivity)
      (fun x => tailWeight (dist x.val z / 10000))
    refine le_trans (h ?_) (le_of_eq (by ring))
    intro x
    unfold tailWeight
    refine ⟨by positivity, le_of_eq ?_⟩
    rw [max_eq_right (by linarith [hs x] : 1 ≤ dist x.val z / 10000 / 2),
      div_div, div_pow, inv_div, div_eq_mul_inv]
    ring

/-- Every nearest-point term is among the nonnegative summands indexed by Y. -/
private theorem nearest_weight :
    ∃ B : ℝ, 0 < B ∧ ∀ X : Finset Point, spaced X → ∀ Y : Finset Point, Y.Nonempty →
      (∑ x ∈ X, tailWeight (Metric.infDist x Y / 10000)) ≤ B * Y.card := by
  obtain ⟨B, hB, hb⟩ := weight_sum
  refine ⟨B, hB, ?_⟩
  intro X hX Y hY
  calc
    _ ≤ ∑ x ∈ X, ∑ y ∈ Y, tailWeight (dist x y / 10000) := by
      refine Finset.sum_le_sum fun x _ => ?_
      obtain ⟨y, hy, hdist⟩ := Y.finite_toSet.isCompact.exists_infDist_eq_dist
        (Finset.coe_nonempty.mpr hY) x
      rw [hdist]
      exact Finset.single_le_sum (f := fun z => tailWeight (dist x z / 10000))
        (fun _ _ => by unfold tailWeight; positivity) (Finset.mem_coe.mp hy)
    _ ≤ _ := by
      rw [Finset.sum_comm]
      refine (Finset.sum_le_card_nsmul _ _ B (fun y _ => hb X hX y)).trans_eq ?_
      rw [nsmul_eq_mul, mul_comm]

/-- P34. The constants for discarded actual and ideal pairs are uniform in L. -/
theorem omittedOfDegree (hd : degreeClaim) : omittedClaim := by
  intro κ D hκ hD
  obtain ⟨e, he, hexp⟩ := exposureOfDegree hd
  obtain ⟨_, _, htail⟩ := tailProof κ hκ
  obtain ⟨A, hA, ha⟩ := omitted_per_site
  obtain ⟨B, hB, hb⟩ := nearest_weight
  refine ⟨min e ((1 / 20) / D), A * 2 ^ 5 + A * B,
    lt_min he (by positivity), by positivity, ?_⟩
  intro α hα hsmall V hV L hL X hne hX R cost
  obtain ⟨hmin, h10⟩ := lt_min_iff.mp hsmall
  obtain ⟨heα, hDα⟩ := lt_min_iff.mp hmin
  have hδ : D * α ≤ 1 / 20 := by rw [mul_comm]; exact ((lt_div_iff₀ hD).mp hDα).le
  have hspace : spaced X := fun x hx y hy hxy => by linarith [hX x hx y hy hxy]
  have hsite (x : Point) : cost x ≤ A * α * tailWeight (R x) :=
    ha α hα.le V (fun r hr => by
      have h := ((htail α hα h10 V hV).2.1 r hr).2
      linarith [abs_nonneg (V r)]) (D * α) hδ X hspace x (R x)
  constructor
  · intro x _ hr
    refine ⟨(deep_cutoff hδ hr).1, (hsite x).trans ?_⟩
    rw [tailWeight, max_eq_right (by linarith : 1 ≤ R x / 2), div_pow, inv_div,
      div_eq_mul_inv]
    calc
      _ = A * 2 ^ 5 * α * (R x ^ 5)⁻¹ := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  · obtain ⟨z, hz⟩ := (hexp α hα (lt_min heα h10) X hne hX).2
    have hbad : (bad α L X).Nonempty := by
      refine ⟨z, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, Or.inl ?_⟩⟩
      intro hg
      have := (Finset.mem_filter.mp hg).2 z hz
      rw [dist_self] at this
      linarith
    refine (Finset.sum_le_sum (fun x _ => hsite x)).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (hb X hspace _ hbad) (by positivity)).trans ?_
    rw [← mul_assoc, mul_right_comm A]
    gcongr
    exact le_add_of_nonneg_left (by positivity)

end Fcc
