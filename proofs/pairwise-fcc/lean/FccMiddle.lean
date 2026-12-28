module

public import FccEstimates
public import FccCharts
import FccMiddlePatch
import FccCommon
import FccTail
import FccShellProof
import FccFluxProof
import Mathlib.Analysis.Calculus.MeanValue

/-!
P35, for every enlarged good-site radius. Compare the middle shells in each
matched patch, charge the remaining roots to missing contacts, and sum the
stacking flux over all good sites.
-/

public section

open Finset

noncomputable section

namespace Fcc

/-- Extend the counting argument of FccCancellation to any nonzero radius. -/
private theorem middleRadius (r : ℝ) (hr : r ≠ 0) (p : ℝ) :
    HasSum (fun v : Vec => if ‖v.val‖ = r then p else 0)
      (({z ∈ lattice | ‖z‖ = r}.ncard : ℝ) * p) := by
  let S := {v : Vec | ‖v.val‖ = r}
  have he : Subtype.val '' S = {z ∈ lattice | ‖z‖ = r} := by
    ext z
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v.property.1, hv⟩
    · rintro ⟨hz, hn⟩
      exact ⟨⟨z, hz, norm_ne_zero_iff.mp (hn.trans_ne hr)⟩, hn, rfl⟩
  have hf : S.Finite := Set.Finite.of_finite_image (he.symm ▸ shell_finite r)
    Subtype.val_injective.injOn
  rw [← he, Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_eq_toFinset_card S hf, ← nsmul_eq_mul, ← sum_const]
  have heq : (∑ v ∈ hf.toFinset, if ‖v.val‖ = r then p else 0) = ∑ _v ∈ hf.toFinset, p :=
    sum_congr rfl fun _ hv => ite_eq_left (hf.mem_toFinset.mp hv)
  rw [← heq]
  exact hasSum_sum_of_ne_finset_zero fun _ hv => ite_eq_right (mt hf.mem_toFinset.mpr hv)

private theorem middleReference (V : ℝ → ℝ) :
    (∑' v : Vec, if 1 < ‖v.val‖ ∧ ‖v.val‖ ≤ Real.sqrt (7 / 2) then V ‖v.val‖ else 0) =
      6 * V (Real.sqrt 2) + 24 * V (Real.sqrt 3) := by
  have h := (middleRadius (Real.sqrt 2) (by positivity) (V (Real.sqrt 2))).add
    (middleRadius (Real.sqrt 3) (by positivity) (V (Real.sqrt 3)))
  rw [shellCount.2.2.2.1, shellCount.2.2.2.2, Nat.cast_ofNat, Nat.cast_ofNat] at h
  rw [← h.tsum_eq]
  apply tsum_congr
  intro v
  have h₂ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h₃ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7 / 2)
  split
  next hr =>
    obtain ⟨n, hn⟩ := norm_sq_nat _ v.property.1
    have hl : 1 < n := by exact_mod_cast (show 1 < (n : ℝ) by nlinarith [hr.1])
    have hu : n < 4 := by
      exact_mod_cast (show (n : ℝ) < 4 by nlinarith [hr.2, norm_nonneg v.val])
    have hne : Real.sqrt 2 ≠ Real.sqrt 3 := by intro he; rw [he] at h₂; linarith
    rw [← Real.sqrt_sq (norm_nonneg v.val), hn]
    rcases (show n = 2 ∨ n = 3 by omega) with rfl | rfl <;> simp [hne, hne.symm]
  next hr =>
    have nh (s : ℝ) (hle : 1 < s) (hup : s ≤ 7 / 2) : ‖v.val‖ ≠ Real.sqrt s := by
      intro he
      exact hr ⟨he.symm ▸ Real.lt_sqrt_of_sq_lt (by simpa using hle),
        he.symm ▸ Real.sqrt_le_sqrt hup⟩
    simp [nh 2 (by norm_num) (by norm_num), nh 3 (by norm_num) (by norm_num)]

private theorem middleControl {κ α : ℝ} {V : ℝ → ℝ} (hα : 0 < α) (ha : α < 1 / 10)
    (hV : admissible κ α V) :
    ∀ r ∈ Set.Icc (1 + α) (Real.sqrt (7 / 2)),
      |V r| ≤ 12 * α ^ ((1 : ℝ) / 4) ∧
      ∀ s ∈ Set.Icc (1 + α) (Real.sqrt (7 / 2)),
        |V r - V s| ≤ 12 * α ^ ((1 : ℝ) / 4) * |r - s| := by
  have hb := (tailUniform κ α hα ha V hV).2.2.1
  intro r hr
  refine ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans (hb _ hr), ?_⟩
  intro s hs
  simp only [← Real.norm_eq_abs]
  apply Convex.norm_image_sub_le_of_norm_deriv_le _ _ (convex_Icc _ _) hs hr
  · intro t ht
    exact (hV.1.differentiableOn (by simp)).differentiableAt (Ici_mem_nhds (by linarith [ht.1]))
  · intro t ht
    rw [Real.norm_eq_abs]
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hb _ ht)

private def middleAtoms (α : ℝ) (X : Finset Point) (x : Point) :=
  {y ∈ X | 1 + α < dist x y ∧ dist x y ≤ Real.sqrt (7 / 2)}

private theorem middleInterval {s α : ℝ} (ha : α ≤ 1 / 10)
    (hl : Real.sqrt 2 ≤ s) (hu : s ≤ Real.sqrt (7 / 2)) :
    s ∈ Set.Icc (1 + α) (Real.sqrt (7 / 2)) :=
  ⟨le_trans (by linarith : 1 + α ≤ 11 / 10)
    (((Real.le_sqrt (by norm_num) (by norm_num : (0 : ℝ) ≤ 2)).mpr (by norm_num)).trans hl), hu⟩

private def middleMass (α : ℝ) (X : Finset Point) (x : Point) : ℝ :=
  2 * hexType α X x + flux (contacts α X) (hexType α X) x / 3

/-- Displacing a matched site costs at most the slope bound times Cα. -/
private theorem middleGood {κ α ε C K : ℝ} {V : ℝ → ℝ} {X : Finset Point} {x : Point}
    (hα : 0 < α) (ha : α < 1 / 10) (hV : admissible κ α V)
    (hp : fixedPatch α ε C X x) (hn : (#(middleAtoms α X x) : ℝ) ≤ K) :
    middleMass α X x * (V (Real.sqrt (8 / 3)) - 3 * V (Real.sqrt 3)) -
        K * (12 * |C|) * α ^ ((5 : ℝ) / 4) ≤ middleDifference V α X x := by
  obtain ⟨S, u, hu, hs, he⟩ := middlePatch hp V
  have hb : Set.BijOn u S (middleAtoms α X x) := hu
  have hcard : (#S : ℝ) ≤ K := by
    have hh := hb.ncard_eq
    rw [Set.ncard_coe_finset, Set.ncard_coe_finset] at hh
    rwa [hh]
  have hd (z : Point) (hz : z ∈ S) :
      V ‖z‖ - V (dist x (u z)) ≤ 12 * |C| * α ^ ((5 : ℝ) / 4) := by
    obtain ⟨hl, hq, hdist⟩ := hs z hz
    have ⟨hr, ht⟩ := (mem_filter.mp (hb.mapsTo hz)).2
    have h := (middleControl hα ha hV _ ⟨hr.le, ht⟩).2 _ (middleInterval ha.le hl hq)
    have h' := h.trans (mul_le_mul_of_nonneg_left (hdist.trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) hα.le)) (by positivity))
    rw [show (5 : ℝ) / 4 = 1 / 4 + 1 by norm_num, Real.rpow_add hα, Real.rpow_one]
    linarith [(abs_le.mp h').1]
  have hb' := (sum_le_sum hd).trans (show (∑ _z ∈ S, 12 * |C| * α ^ ((5 : ℝ) / 4)) ≤
      K * (12 * |C| * α ^ ((5 : ℝ) / 4)) by
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (by positivity))
  have hsum : (∑ z ∈ S, V (dist x (u z))) = ∑ y ∈ middleAtoms α X x, V (dist x y) :=
    sum_nbij u hb.mapsTo hb.injOn hb.surjOn fun _ _ => rfl
  rw [sum_sub_distrib, hsum, he] at hb'
  unfold middleDifference middleMass
  dsimp only
  rw [middleReference]
  unfold middleAtoms at hb'
  linarith

private theorem middleBad {κ α K : ℝ} {V : ℝ → ℝ} {X : Finset Point} {x : Point}
    (hα : 0 < α) (ha : α < 1 / 10) (hV : admissible κ α V)
    (hn : (#(middleAtoms α X x) : ℝ) ≤ K) :
    -((K + 30) * 12 * α ^ ((1 : ℝ) / 4)) ≤ middleDifference V α X x := by
  let E := 12 * α ^ ((1 : ℝ) / 4)
  have h (y : Point) (hy : y ∈ middleAtoms α X x) : -E ≤ V (dist x y) := by
    obtain ⟨hl, hu⟩ := (mem_filter.mp hy).2
    exact (abs_le.mp (middleControl hα ha hV _ ⟨hl.le, hu⟩).1).1
  have hs : -(K * E) ≤ ∑ y ∈ middleAtoms α X x, V (dist x y) := by
    refine le_trans ?_ (sum_le_sum h)
    rw [sum_const, nsmul_eq_mul, mul_neg, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right hn (by unfold E; positivity)
  have h₂ := (abs_le.mp (middleControl hα ha hV _
    (middleInterval ha.le le_rfl (Real.sqrt_le_sqrt (by norm_num)))).1).2
  have h₃ := (abs_le.mp (middleControl hα ha hV _
    (middleInterval ha.le (Real.sqrt_le_sqrt (show (2 : ℝ) ≤ 3 by norm_num))
      (Real.sqrt_le_sqrt (by norm_num)))).1).2
  unfold middleDifference
  dsimp only
  rw [middleReference]
  unfold middleAtoms E at hs
  linarith

private theorem middleStack {α : ℝ} (L : ℝ) (X : Finset Point) (ha : α < 1 / 10)
    (hd : ∀ x ∈ X \ good α L X, (contacts α X x).card ≤ 12) :
    2 * hexCount α L X - 4 * ((X \ good α L X).card : ℝ) ≤
      ∑ x ∈ collar α L X ∩ good α L X, middleMass α X x := by
  have hsymm : ∀ x ∈ X, ∀ y ∈ X, y ∈ contacts α X x ↔ x ∈ contacts α X y := by
    intro x hx y hy
    simp [contacts, hx, hy, dist_comm x, ne_comm]
  have hzero (x : Point) (hx : x ∈ good α L X) (hn : x ∉ collar α L X ∩ good α L X) :
      middleMass α X x = 0 := by
    have hx' := (mem_filter.mp hx).1
    have hr : 2 ≤ chartRadius α L X x :=
      le_of_not_gt fun h => hn (mem_inter.mpr ⟨mem_filter.mpr ⟨hx', h⟩, hx⟩)
    obtain ⟨hz, hy⟩ := cubic_near_active ha hx' hr
    have hf : flux (contacts α X) (hexType α X) x = 0 :=
      sum_eq_zero fun z h => sub_eq_zero.mpr ((hy z h).trans hz.symm)
    simp [middleMass, hz, hf]
  rw [sum_subset inter_subset_right hzero]
  have h := discrepancy X (good α L X) (contacts α X) (hexType α X) (middleMass α X)
    (filter_subset _ _) (fun _ _ => filter_subset _ _) hsymm hd
    (by intro x _; unfold hexType; dsimp only; split <;> norm_num) (fun _ _ => rfl)
  unfold hexCount
  linarith [(abs_le.mp h).1]

private theorem middleSum {κ α ε L C D : ℝ} {V : ℝ → ℝ} {X : Finset Point}
    (hα : 0 < α) (ha : α < 1 / 10) (hV : admissible κ α V)
    (hP : ∀ x ∈ collar α L X ∩ good α L X, fixedPatch α ε C X x)
    (hn : ∀ x, (#(middleAtoms α X x) : ℝ) ≤ D) :
    let Y := collar α L X
    let G := good α L X
    (∑ x ∈ Y ∩ G, middleMass α X x) * (V (Real.sqrt (8 / 3)) - 3 * V (Real.sqrt 3)) -
      (D + 30) * 12 * α ^ ((1 : ℝ) / 4) * (X \ G).card -
      D * (12 * |C|) * α ^ ((5 : ℝ) / 4) * Y.card ≤ ∑ x ∈ Y, middleDifference V α X x := by
  intro Y G
  have hD : 0 ≤ D := (Nat.cast_nonneg _).trans (hn 0)
  have hg := sum_le_sum (s := Y ∩ G) fun x hx => middleGood hα ha hV (hP x hx) (hn x)
  have hb := sum_le_sum (s := Y \ G) fun x _ => middleBad hα ha hV (hn x)
  rw [sum_sub_distrib, ← sum_mul, sum_const, nsmul_eq_mul] at hg
  rw [sum_const, nsmul_eq_mul] at hb
  have hY : Y ⊆ X := filter_subset _ _
  have h₁ : (#(Y ∩ G) : ℝ) ≤ #Y := Nat.cast_le.mpr (card_le_card inter_subset_left)
  have h₂ : (#(Y \ G) : ℝ) ≤ #(X \ G) := by
    exact Nat.cast_le.mpr (card_le_card (sdiff_subset_sdiff hY (Subset.refl G)))
  have h₃ := mul_le_mul_of_nonneg_left h₁
    (by positivity : 0 ≤ D * (12 * |C|) * α ^ ((5 : ℝ) / 4))
  have h₄ := mul_le_mul_of_nonneg_left h₂
    (by positivity : 0 ≤ (D + 30) * 12 * α ^ ((1 : ℝ) / 4))
  rw [← sum_inter_add_sum_sdiff Y G]
  linarith only [hg, hb, h₃, h₄]

private theorem middleCost {κ α ε L C D : ℝ} {V : ℝ → ℝ} {X : Finset Point}
    (hα : 0 < α) (ha : α < 1 / 10) (hV : admissible κ α V)
    (hP : ∀ x ∈ collar α L X ∩ good α L X, fixedPatch α ε C X x)
    (hd : ∀ x ∈ X \ good α L X, (contacts α X x).card ≤ 12)
    (hn : ∀ x, (#(middleAtoms α X x) : ℝ) ≤ D) :
    2 * Real.sqrt α * hexCount α L X -
      ((D + 30) * 12 + 48) * α ^ ((1 : ℝ) / 4) * (X \ good α L X).card -
      D * (12 * |C|) * α ^ ((5 : ℝ) / 4) * (collar α L X).card ≤
      ∑ x ∈ collar α L X, middleDifference V α X x := by
  have hhex : 0 ≤ hexCount α L X := by
    apply sum_nonneg
    intro x _
    unfold hexType
    dsimp only
    split <;> norm_num
  have hlow := hV.2.2.2.2.2.2.2.2.1
  have hup := (tailUniform κ α hα ha V hV).2.2.2
  have h₁ := mul_le_mul_of_nonneg_right (middleStack L X ha hd)
    ((Real.sqrt_nonneg _).trans hlow)
  have h₂ := mul_le_mul_of_nonneg_right hlow hhex
  have h₃ := mul_le_mul_of_nonneg_right hup (Nat.cast_nonneg (X \ good α L X).card)
  refine le_trans ?_ (middleSum hα ha hV hP hn)
  linarith only [h₁, h₂, h₃]

private theorem middleScale {a r k m n C : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hm : 0 ≤ m)
    (hn : n ≤ k * m) (hc : a * k ≤ C) : a * r * n ≤ C * r * m := by
  calc
    _ ≤ a * r * (k * m) := mul_le_mul_of_nonneg_left hn (mul_nonneg ha hr)
    _ = a * k * (r * m) := by ring
    _ ≤ C * (r * m) := mul_le_mul_of_nonneg_right hc (mul_nonneg hr hm)
    _ = _ := (mul_assoc _ _ _).symm

private theorem middleNear (α L : ℝ) (X : Finset Point) (x : Point) (hx : x ∈ X \ good α L X) :
    ∃ y ∈ deficient α X, dist x y ≤ L := by
  obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
  simp only [good, mem_filter, hx, true_and] at hn
  push Not at hn
  exact hn

/-- P35. The middle-range estimate continues to hold for any larger exclusion
radius. Only the constant multiplying the deficit needs to grow with L. -/
theorem collarOfPatch (hd : degreeClaim) (hp : patchClaim) :
    ∃ L₀ : ℝ, 16 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ κ : ℝ, 0 < κ →
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ α : ℝ, 0 < α → α < min a (1 / 10) →
    ∀ V : ℝ → ℝ, admissible κ α V → ∀ X : Finset Point, X.Nonempty → separated α X →
      let b : ℝ := (bad α L X).card
      let gain := 2 * Real.sqrt α * hexCount α L X
      gain - C * α ^ ((1 : ℝ) / 4) * missing α X - C * α ^ ((5 : ℝ) / 4) * b ≤
        ∑ x ∈ collar α L X, middleDifference V α X x := by
  obtain ⟨L₀, a, B, hL₀, ha, hB, hpatch⟩ := hp 1 one_pos
  obtain ⟨e, he, hexp⟩ := exposureOfDegree hd
  obtain ⟨d, hd', hdeg⟩ := hd
  obtain ⟨K, hK, hnear⟩ := sitesNearSet
  refine ⟨L₀, hL₀, ?_⟩
  intro L hL κ _
  have hl : 0 ≤ L := by linarith
  let D := K * (1 + 2) ^ 3
  let C := max (((D + 30) * 12 + 48) * (K * (1 + L) ^ 3))
    (D * (12 * |B|) * (K * (1 + 20000) ^ 3))
  have hD : 0 < D := by unfold D; positivity
  refine ⟨min a (min e d), C, by positivity, by unfold C; positivity, ?_⟩
  intro α hα hs V hV X hne hX
  obtain ⟨ht, hten⟩ := lt_min_iff.mp hs
  obtain ⟨ha', ht'⟩ := lt_min_iff.mp ht
  obtain ⟨he', hdα⟩ := lt_min_iff.mp ht'
  obtain ⟨hdeg', hm⟩ := hdeg α hα (lt_min hdα hten) X hX
  have hbad := (hexp α hα (lt_min he' hten) X hne hX).2.mono (deficient_subset_bad hl X)
  have near := hnear X (spaced_of_separated hten hX)
  have hj := near _ _ L hl sdiff_subset (middleNear α L X)
  have hy := near _ _ 20000 (by norm_num) (filter_subset _ X) (collarNear hbad)
  have hn (x : Point) : (#(middleAtoms α X x) : ℝ) ≤ D := by
    have hb (y : Point) (hy : y ∈ middleAtoms α X x) : ∃ z ∈ ({x} : Finset Point), dist y z ≤ 2 :=
      ⟨x, mem_singleton_self _, (dist_comm y x).trans_le ((mem_filter.mp hy).2.2.trans
        ((Real.sqrt_le_iff).mpr (by norm_num)))⟩
    have h := near {x} _ 2 (by norm_num) (filter_subset _ _) hb
    simpa [D, middleAtoms] using h
  have hP := (hpatch α hα ha' X hX).1
  refine le_trans ?_ (middleCost hα hten hV (fun x hx => hP x
    (good_antitone α X hL (mem_inter.mp hx).2)) (fun x hx => (hdeg' x (mem_sdiff.mp hx).1).1) hn)
  refine sub_le_sub (sub_le_sub_left ?_ _) ?_
  · have hj' := hj.trans (mul_le_mul_of_nonneg_left hm (by positivity))
    exact middleScale (by positivity) (by positivity) ((Nat.cast_nonneg _).trans hm) hj'
      (le_max_left _ _)
  · exact middleScale (by positivity) (by positivity) (Nat.cast_nonneg _) hy (le_max_right _ _)

end Fcc
