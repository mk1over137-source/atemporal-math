module

public import FccEstimates

/-!
P07. Greedy colouring bounds the loss from all noncore pairs incident to a removed site.
The colour count is the maximum degree plus one, as in Tau Ceti's
`SimpleGraph.colorable_maxDegree_add_one`. Here the graph is given by the core cutoff on a finset.
-/

public section

namespace Fcc

/-- Each new site contributes its outgoing energy exactly once. -/
theorem energy_insert (V : ℝ → ℝ) {X : Finset Point} {x : Point} (hx : x ∉ X) :
    energy V (insert x X) = energy V X + ∑ y ∈ X, V (dist x y) := by
  have hd : Disjoint X.offDiag ({x} ×ˢ X) := by
    simp only [Finset.disjoint_left, Finset.mem_offDiag, Finset.mem_product, Finset.mem_singleton]
    grind
  have hd' : Disjoint (X.offDiag ∪ {x} ×ˢ X) (X ×ˢ {x}) := by
    simp only [Finset.disjoint_left, Finset.mem_offDiag, Finset.mem_union,
      Finset.mem_product, Finset.mem_singleton]
    grind
  rw [energy, Finset.offDiag_insert hx, Finset.sum_union hd', Finset.sum_union hd, energy]
  simp only [Finset.sum_product, Finset.sum_singleton, dist_comm _ x]
  ring

private theorem coreColor {α : ℝ} {k : ℕ} {X : Finset Point}
    (h : ∀ x ∈ X, coreDegree α X x ≤ k) :
    ∃ c : Point → Fin (k + 1),
      ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y ≤ 1 - α → c x ≠ c y := by
  induction X using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert x X hx ih =>
    obtain ⟨c, hc⟩ := ih (fun y hy => le_trans
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert x X)))
      (h y (Finset.mem_insert_of_mem hy)))
    let N := (insert x X).filter fun y => y ≠ x ∧ dist x y ≤ 1 - α
    have hn : (N.image c).card < (Finset.univ : Finset (Fin (k + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact Nat.lt_succ_of_le (Finset.card_image_le.trans (h x (Finset.mem_insert_self _ _)))
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hn
    have hc' (y : Point) (hy : y ∈ X) (hd : dist x y ≤ 1 - α) : c y ≠ i := by
      intro he
      apply hi
      exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr
        ⟨Finset.mem_insert_of_mem hy, ne_of_mem_of_not_mem hy hx, hd⟩, he⟩
    refine ⟨fun y => if y = x then i else c y, ?_⟩
    intro y hy z hz hne hd
    rcases Finset.mem_insert.mp hy with rfl | hy' <;>
      rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact (hne rfl).elim
    · simpa [hne.symm] using (hc' _ hz' hd).symm
    · simpa [hne] using hc' _ hy' ((dist_comm _ _).le.trans hd)
    · simpa [ne_of_mem_of_not_mem hy' hx, ne_of_mem_of_not_mem hz' hx] using
        hc y hy' z hz' hne hd

private theorem separatedCost (hp : packingClaim) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ V : ℝ → ℝ,
      (∀ r ∈ Set.Icc 0 (Real.sqrt (7 / 2)), -B ≤ V r) →
      (∀ r : ℝ, Real.sqrt (7 / 2) ≤ r → -(r ^ 8)⁻¹ ≤ V r) →
      ∀ (x : Point) (Y : Finset Point), spaced Y → -C ≤ ∑ y ∈ Y, V (dist x y) := by
  obtain ⟨H, hH, hb⟩ := hp.1
  obtain ⟨D, hD, hd⟩ := hp.2 8 (by norm_num)
  refine ⟨H * (1 + 2) ^ 3 * |B| + D, by positivity, ?_⟩
  intro V hnear hfar x Y hY
  let p := fun y => dist x y ≤ Real.sqrt (7 / 2)
  rw [← Finset.sum_filter_add_sum_filter_not Y p, neg_add]
  apply add_le_add
  · obtain ⟨hf, hc⟩ := hb Y hY x 2 (by norm_num)
    have hsub : ↑(Y.filter p) ⊆ (Y : Set Point) ∩ Metric.closedBall x 2 := by
      intro y hy
      obtain ⟨hy', hyq⟩ := Finset.mem_filter.mp hy
      refine ⟨hy', Metric.mem_closedBall.mpr ?_⟩
      rw [dist_comm]
      exact le_trans hyq (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
    have hnum : ((Y.filter p).card : ℝ) ≤ H * (1 + 2) ^ 3 := by
      apply le_trans _ hc
      rw [← Set.ncard_coe_finset]
      exact_mod_cast Set.ncard_le_ncard hsub hf
    have h := Finset.card_nsmul_le_sum (Y.filter p) (fun y => V (dist x y)) (-|B|)
      (fun y hy => (neg_le_neg (le_abs_self B)).trans
        (hnear _ ⟨dist_nonneg, (Finset.mem_filter.mp hy).2⟩))
    rw [nsmul_eq_mul, mul_neg] at h
    exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_right hnum (abs_nonneg _))) h
  · let Z := Y.filter fun y => ¬p y
    have hq (y : Point) (hy : y ∈ Z) : Real.sqrt (7 / 2) ≤ dist x y :=
      (lt_of_not_ge (Finset.mem_filter.mp hy).2).le
    let i : Z → {y : Point // y ∈ (Y : Set Point) ∧ 1 ≤ dist y x} := fun y =>
      ⟨y.val, (Finset.mem_filter.mp y.property).1, by
        rw [dist_comm]
        exact le_trans (Real.one_le_sqrt.mpr (by norm_num)) (hq _ y.property)⟩
    have hi : Function.Injective i := fun _ _ h => Subtype.ext (Subtype.mk.inj h)
    obtain ⟨hs, ht⟩ := hd Y hY x 1 le_rfl
    have hm := (hs.sum_le_tsum (Z.attach.image i)
      (fun _ _ => Real.rpow_nonneg dist_nonneg _)).trans ht
    rw [Finset.sum_image hi.injOn, Real.one_rpow, mul_one] at hm
    simp only [i, dist_comm _ x, Real.rpow_neg dist_nonneg, Real.rpow_ofNat] at hm
    rw [← Finset.sum_attach]
    exact le_trans (neg_le_neg hm) (by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun y _ => hfar _ (hq _ y.property))

private theorem colorCost {α C : ℝ} {k : ℕ} (hα : α ≤ 1 / 10)
    (f : Point → ℝ) (h : ∀ Y : Finset Point, spaced Y → -C ≤ ∑ y ∈ Y, f y)
    (S : Finset Point) (hk : ∀ y ∈ S, coreDegree α S y ≤ k) :
    -(C * (k + 1 : ℝ)) ≤ ∑ y ∈ S, f y := by
  obtain ⟨c, hc⟩ := coreColor hk
  have hy (i : Fin (k + 1)) : spaced (S.filter (fun y => c y = i)) := by
    intro y hY z hZ hne
    obtain ⟨hy, hiy⟩ := Finset.mem_filter.mp hY
    obtain ⟨hz, hiz⟩ := Finset.mem_filter.mp hZ
    have hd := lt_of_not_ge fun h' => hc y hy z hz hne h' (hiy.trans hiz.symm)
    linarith
  rw [← Finset.sum_fiberwise S c]
  have hs := Finset.card_nsmul_le_sum Finset.univ
    (fun i => ∑ y ∈ S.filter (fun y => c y = i), f y) (-C) (fun i _ => h _ (hy i))
  simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
    mul_neg, mul_comm C] using hs

private theorem removalCost {α C : ℝ} {V : ℝ → ℝ} (hα : α ≤ 1 / 10)
    {X : Finset Point} {x : Point} (hx : x ∈ X)
    (hcore : ∀ r ∈ Set.Ioc 0 (1 - α), α⁻¹ ≤ V r)
    (hc : ∀ Y : Finset Point, spaced Y → -C ≤ ∑ y ∈ Y, V (dist x y))
    (hm : ∀ y ∈ X, coreDegree α X y ≤ coreDegree α X x) :
    (coreDegree α X x : ℝ) / α - C * ((coreDegree α X x : ℝ) + 1) ≤
      energy V X - energy V (X.erase x) := by
  have he := energy_insert V (Finset.notMem_erase x X)
  rw [Finset.insert_erase hx] at he
  let p := fun y => dist x y ≤ 1 - α
  rw [he, add_sub_cancel_left, ← Finset.sum_filter_add_sum_filter_not _ p, sub_eq_add_neg]
  apply add_le_add
  · have hc' : coreDegree α X x = ((X.erase x).filter p).card := by
      unfold coreDegree
      congr 1
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase, p]
      tauto
    rw [hc', div_eq_mul_inv, ← nsmul_eq_mul]
    apply Finset.card_nsmul_le_sum
    intro y hy
    obtain ⟨hy', hd⟩ := Finset.mem_filter.mp hy
    exact hcore _ ⟨dist_pos.mpr (Finset.mem_erase.mp hy').1.symm, hd⟩
  · apply colorCost hα _ hc
    have hs : (X.erase x).filter (fun y => ¬p y) ⊆ X :=
      (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
    intro y hy
    exact (Finset.card_le_card (Finset.filter_subset_filter _ hs)).trans (hm y (hs hy))

private theorem iterateRemoval {α : ℝ} {V : ℝ → ℝ} (hb : bulk V ≤ 0)
    (h : ∀ (X : Finset Point), ∀ x ∈ X, 1 ≤ coreDegree α X x →
      (∀ y ∈ X, coreDegree α X y ≤ coreDegree α X x) →
      1 / (2 * α) ≤ energy V X - energy V (X.erase x))
    (X : Finset Point) (hne : X.Nonempty) :
    ∃ Y ⊆ X, Y.Nonempty ∧ separated α Y ∧
      energy V Y - Y.card * bulk V + ((X.card : ℝ) - Y.card) / (2 * α) ≤
        energy V X - X.card * bulk V := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    obtain ⟨x, hx, hm⟩ := X.exists_max_image (coreDegree α X) hne
    by_cases hk : 1 ≤ coreDegree α X x
    · obtain ⟨z, hz⟩ := Finset.card_pos.mp hk
      obtain ⟨hz', hz0, _⟩ := Finset.mem_filter.mp hz
      have hne' : (X.erase x).Nonempty := ⟨z, Finset.mem_erase.mpr ⟨hz0, hz'⟩⟩
      obtain ⟨Y, hY, hneY, hsY, he⟩ := ih (X.erase x) (Finset.erase_ssubset hx) hne'
      refine ⟨Y, hY.trans (Finset.erase_subset _ _), hneY, hsY, ?_⟩
      rw [← Finset.card_erase_add_one hx, Nat.cast_add, Nat.cast_one]
      have hstep := h X x hx hk hm
      simp only [div_eq_mul_inv] at he hstep ⊢
      linarith
    · refine ⟨X, Finset.Subset.refl _, hne, ?_, by simp⟩
      intro y hy z hz hne
      by_contra! hd
      have hpos : 1 ≤ coreDegree α X y :=
        Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hne.symm, hd⟩⟩
      exact hk (hpos.trans (hm y hy))

private theorem removalScale {C α k : ℝ} (ha : 0 < α) (hc : α * C ≤ 1 / 4) (hk : 1 ≤ k) :
    1 / (2 * α) ≤ k / α - C * (k + 1) := by
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ k + 1 by linarith)]

private theorem wellFloor {κ p t v : ℝ} (hk : 0 ≤ κ) (hd : |p| ≤ 1) (ht : |t| ≤ 1)
    (hw : -1 + p * t + κ * t ^ 2 ≤ v) : -2 ≤ v := by
  have hp : |p * t| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hd).trans ht
  linarith [(abs_le.mp hp).1, mul_nonneg hk (sq_nonneg t)]

/-- P07. Delete maximum-degree sites until the core graph has no edges. -/
theorem pruningOfEstimates (ht : tailClaim) (hp : packingClaim) (hs : latticeSumClaim) :
    pruningClaim := by
  intro κ hk
  obtain ⟨D, _, hd, _, hs'⟩ := hs κ hk
  obtain ⟨B, hb, ht'⟩ := ht κ hk
  obtain ⟨C, hc, hl⟩ := separatedCost hp (B + 2)
  refine ⟨min (D⁻¹ ^ 4) ((1 / 4) / C), C, lt_min (by positivity) (by positivity), hc, ?_⟩
  intro α ha hsmall V hV
  obtain ⟨h, hten⟩ := lt_min_iff.mp hsmall
  obtain ⟨hD, hC⟩ := lt_min_iff.mp h
  have h1 : α ≤ 1 := by linarith
  have hscale : D * α ^ ((1 : ℝ) / 4) ≤ 1 := by
    have hpow := Real.rpow_le_rpow ha.le hD.le (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have he : (D⁻¹ ^ 4) ^ ((1 : ℝ) / 4) = D⁻¹ := by
      simpa using Real.pow_rpow_inv_natCast (inv_nonneg.mpr hd.le) (by decide : 4 ≠ 0)
    rw [he] at hpow
    exact (mul_le_mul_of_nonneg_left hpow hd.le).trans_eq (mul_inv_cancel₀ hd.ne')
  obtain ⟨_, _, he, hd'⟩ := hs' α ha hten V hV
  have hbulk : bulk V < 0 := by linarith [(abs_le.mp he).2]
  obtain ⟨_, hfar, hmid, _⟩ := ht' α ha hten V hV
  obtain ⟨_, _, _, _, hcore, hw, _⟩ := hV
  have hnear (r : ℝ) (hr : r ∈ Set.Icc 0 (Real.sqrt (7 / 2))) : -(B + 2) ≤ V r := by
    rcases le_total r (1 - α) with h | h
    · linarith [hcore _ ⟨hr.1, h⟩, inv_nonneg.mpr ha.le]
    rcases le_total r (1 + α) with h' | h'
    · have hr' : |r - 1| ≤ α := abs_le.mpr ⟨by linarith, by linarith⟩
      have hw' := hw _ hr'
      rw [add_sub_cancel] at hw'
      linarith [wellFloor hk.le (hd'.trans hscale) (hr'.trans h1) hw']
    have hlow := hmid r ⟨h', hr.2⟩
    have hA := Real.rpow_le_one ha.le h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    linarith [neg_le_abs (V r), abs_nonneg (deriv V r), mul_le_of_le_one_right hb.le hA]
  have htail (r : ℝ) (hr : Real.sqrt (7 / 2) ≤ r) : -(r ^ 8)⁻¹ ≤ V r := by
    have hr0 := (Real.sqrt_nonneg _).trans hr
    linarith [(hfar r hr).2, neg_le_abs (V r), abs_nonneg (V r),
      mul_le_of_le_one_left (by positivity : 0 ≤ (r ^ 8)⁻¹) h1]
  have hy := hl V hnear htail
  have hstep (X : Finset Point) (x : Point) (hx : x ∈ X) (hkx : 1 ≤ coreDegree α X x)
      (hm : ∀ y ∈ X, coreDegree α X y ≤ coreDegree α X x) :=
    And.intro (removalScale ha ((le_div_iff₀ hc).mp hC.le)
      (show (1 : ℝ) ≤ coreDegree α X x by exact_mod_cast hkx))
      (removalCost hten.le hx (fun r hr => hcore r ⟨hr.1.le, hr.2⟩) (hy x) hm)
  exact ⟨hbulk, fun X hX => ⟨hstep X, iterateRemoval hbulk.le
    (fun Y y yY hk' hm => (hstep Y y yY hk' hm).1.trans (hstep Y y yY hk' hm).2) X hX⟩⟩

end Fcc
