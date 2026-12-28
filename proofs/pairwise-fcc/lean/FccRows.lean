module

public import FccAnalytic
public import FccRetained
public import FccOmitted
import FccMove

/-!
P34–37. Count outgoing pairs, removing the ideal unit shell once per root.
The ideal reference lengths are the same as those used by the retained bonds.
Outside a chart the middle range ends at √(7/2). Only the omitted parts of the
two sums require absolute bounds.
-/

public section

namespace Fcc

private noncomputable def outerSites (α : ℝ) (X : Finset Point) (x : Point) :=
  X.filter fun y => 1 + α < dist x y

private noncomputable def idealRange (V : ℝ → ℝ) (T : ℝ) :=
  ∑' v : Vec, if 1 < ‖v.val‖ ∧ ‖v.val‖ ≤ T then V ‖v.val‖ else 0

private theorem ideal_upper {V : ℝ → ℝ} (h1 : V 1 ≤ -1)
    (hs : Summable (fun v : Vec => V ‖v.val‖)) (T : ℝ) :
    2 * bulk V + 12 ≤ idealRange V T +
      ∑' v : Vec, if T < ‖v.val‖ then |V ‖v.val‖| else 0 := by
  have hm : Summable (fun v : Vec => if 1 < ‖v.val‖ ∧ ‖v.val‖ ≤ T then V ‖v.val‖ else 0) := by
    refine (hs.indicator {v | 1 < ‖v.val‖ ∧ ‖v.val‖ ≤ T}).congr fun v => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  have ht : Summable (fun v : Vec => if T < ‖v.val‖ then |V ‖v.val‖| else 0) := by
    refine (hs.abs.indicator {v | T < ‖v.val‖}).congr fun v => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  have h := hs.hasSum.sub (hasSum_unitShell (-1))
  rw [show (∑' v : Vec, V ‖v.val‖) - 12 * -1 = 2 * bulk V + 12 by unfold bulk; ring] at h
  refine hasSum_le ?_ h (hm.hasSum.add ht.hasSum)
  intro v
  rcases (norm_vec_ge_one v).eq_or_lt with hv | hv
  · by_cases h : T < 1 <;> simp [← hv, h] <;> linarith [abs_nonneg (V 1)]
  · rcases le_or_gt ‖v.val‖ T with he | he
    · simp [hv, hv.ne', he, not_lt.mpr he]
    · simpa only [hv, hv.ne', he, not_le.mpr he, and_false, ↓reduceIte, sub_zero, zero_add]
        using le_abs_self (V ‖v.val‖)

private theorem ideal_finite {V : ℝ → ℝ} {T : ℝ} {P : Finset Point}
    (hP : ∀ v, v ∈ P ↔ v ∈ lattice ∧ 1 < ‖v‖ ∧ ‖v‖ ≤ T) :
    idealRange V T = ∑ v ∈ P, V ‖v‖ := by
  let f := fun v : Point => fun w : Vec => if w.val = v then V ‖v‖ else 0
  have h (v) (hv : v ∈ P) : HasSum (f v) (V ‖v‖) := by
    obtain ⟨hl, ht, _⟩ := (hP v).mp hv
    let w : Vec := ⟨v, hl, norm_pos_iff.mp (by linarith)⟩
    have hsum := hasSum_single (f := f v) w fun t hn =>
      ite_eq_right (fun he => hn (Subtype.ext he))
    simpa [f, w] using hsum
  refine HasSum.tsum_eq ((hasSum_sum h).congr_fun ?_)
  intro w
  dsimp only [f]
  simp only [Finset.sum_ite_eq, hP, and_iff_right w.property.1]

private theorem missing_actual {A F G : Finset Point} (hF : F ⊆ A) (hG : A \ F ⊆ G)
    (f : Point → ℝ) :
    (∑ y ∈ F, f y) - (∑ y ∈ G, |f y|) ≤ ∑ y ∈ A, f y := by
  have h : -(∑ y ∈ A \ F, f y) ≤ ∑ y ∈ G, |f y| := by
    rw [← Finset.sum_neg_distrib]
    refine (Finset.sum_le_sum fun y _ => neg_le_abs (f y)).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg hG fun _ _ _ => abs_nonneg _
  rw [← Finset.sum_sdiff hF]
  linarith

private theorem truncated_row {α δ R : ℝ} {V : ℝ → ℝ} {X F : Finset Point} {x : Point}
    (h1 : V 1 ≤ -1) (hs : Summable (fun v : Vec => V ‖v.val‖))
    (hF : F ⊆ outerSites α X x)
    (hG : ∀ y ∈ outerSites α X x, y ∉ F →
      if R < 2 then Real.sqrt (7 / 2) < dist x y else (1 - δ) * R ≤ dist x y) :
    (∑ y ∈ F, V (dist x y)) - idealRange V (if R < 2 then Real.sqrt (7 / 2) else R) -
        tailCost V X x δ R ≤
      (∑ y ∈ outerSites α X x, V (dist x y)) - (2 * bulk V + 12) := by
  let G := X.filter fun y =>
    if R < 2 then Real.sqrt (7 / 2) < dist x y else (1 - δ) * R ≤ dist x y
  have hg : outerSites α X x \ F ⊆ G := by
    intro y hy
    obtain ⟨hy, hn⟩ := Finset.mem_sdiff.mp hy
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, hG y hy hn⟩
  unfold tailCost
  dsimp only
  have ha := missing_actual hF hg (fun y => V (dist x y))
  have hi := ideal_upper h1 hs (if R < 2 then Real.sqrt (7 / 2) else R)
  unfold G at ha
  linarith

private theorem chart_root {α T B : ℝ} {X : Finset Point} {x : Point} {u : Point → Point}
    (hu : chart α T B X x u) (hT : 1 < T) :
    innerSite T 0 ∧ Set.BijOn u (star lattice 0) (contacts α X x) ∧
      0 ≤ 1 + α ∧ 0 ≤ B * α := by
  have h0 : (0 : Point) ∈ lattice := ⟨0, by simp, by ext; simp [grid]⟩
  have hi : innerSite T 0 := inner_of_margin h0 (by simpa)
  have hstar := hu.2.2.2.2.2.1 0 hi
  rw [hu.1] at hstar
  obtain ⟨v, hv, hn⟩ := Set.nonempty_of_ncard_ne_zero
    (show {v ∈ lattice | ‖v‖ = 1}.ncard ≠ 0 by rw [shellCount.2.2.1]; decide)
  have he := hstar.mapsTo (show v ∈ star lattice 0 from ⟨hv, by simpa⟩)
  have hd := chartRadiusError hu (v := v) (by rwa [hn])
  rw [hn, mul_one] at hd
  exact ⟨hi, hstar, dist_nonneg.trans (Finset.mem_filter.mp he).2.2, (abs_nonneg _).trans hd⟩

private theorem chart_outer_iff {α T B : ℝ} {X : Finset Point} {x v : Point}
    {u : Point → Point} (hu : chart α T B X x u) (hT : 1 < T)
    (hv : v ∈ latticePatch T) :
    u v ∈ outerSites α X x ↔ 1 < ‖v‖ := by
  obtain ⟨hi, hstar, hα, _⟩ := chart_root hu hT
  have hx : u v ∈ X := hu.2.1.1 ⟨hv.1, Metric.ball_subset_ball (by linarith) hv.2⟩
  have hunit : u v ∈ contacts α X x ↔ ‖v‖ = 1 := by
    constructor
    · intro h
      obtain ⟨w, hw, he⟩ := hstar.surjOn h
      have hw' := hi.2 hw
      have he' := hu.2.2.2.1 hw'.2 hv.2 he
      simpa only [he', dist_zero_right] using hw.2
    · exact fun h => hstar.mapsTo ⟨hv.1, by simpa using h⟩
  rw [outerSites, Finset.mem_filter, and_iff_right hx]
  constructor
  · intro hd
    have hn : u v ≠ x := by
      intro he
      rw [he, dist_self] at hd
      linarith
    have hv0 : v ≠ 0 := fun he => hn (he ▸ hu.1)
    refine (norm_vec_ge_one ⟨v, hv.1, hv0⟩).lt_of_ne ?_
    intro he
    exact (not_lt.mpr (Finset.mem_filter.mp (hunit.mpr he.symm)).2.2) hd
  · intro h
    have hn : u v ≠ x := by
      intro he
      have he' := hu.2.2.2.1 hv.2 hi.1.2 (he.trans hu.1.symm)
      norm_num [he'] at h
    by_contra! hd
    exact h.ne' (hunit.mp (Finset.mem_filter.mpr ⟨hx, hn, hd⟩))

private theorem image_covers {α B R : ℝ} {X P : Finset Point} {x : Point}
    {u : Point → Point} (hu : chart α (40 * R) B X x u) (hr : 1 < 40 * R)
    (hP : ∀ v ∈ lattice, 1 < ‖v‖ → ‖v‖ ≤ R → v ∈ P) :
    ∀ y ∈ outerSites α X x, y ∉ P.image u → (1 - B * α) * R ≤ dist x y := by
  intro y hy hn
  by_contra! h
  have hδ := (chart_root hu hr).2.2.2
  have hR : 0 ≤ R := by linarith
  have hp : 0 < 1 - B * α :=
    pos_of_mul_pos_left (lt_of_le_of_lt dist_nonneg h) hR
  have hxy : dist y x ≤ 40 * R / 4 := by
    rw [dist_comm]
    linarith [mul_nonneg hδ hR]
  obtain ⟨v, hv, rfl⟩ := hu.2.2.2.2.2.2
    (show y ∈ (X : Set Point) ∩ Metric.closedBall x (40 * R / 4) from
      ⟨(Finset.mem_filter.mp hy).1, Metric.mem_closedBall.mpr hxy⟩)
  have ht := (chart_outer_iff hu hr hv).mp hy
  have hd := (abs_le.mp (chartRadiusError hu (v := v) (by simpa using hv.2))).1
  have hv' : ‖v‖ ≤ R := by
    apply (mul_le_mul_iff_right₀ hp).mp
    rw [dist_comm] at hd
    linarith
  exact hn (Finset.mem_image.mpr ⟨v, hP v hv.1 ht hv', rfl⟩)

private theorem chart_truncated_row {α B R : ℝ} {V : ℝ → ℝ} {X P : Finset Point}
    {x : Point} {u : Point → Point} (hu : chart α (40 * R) B X x u) (hr : 2 ≤ R)
    (h1 : V 1 ≤ -1) (hs : Summable (fun v : Vec => V ‖v.val‖))
    (hP : ∀ v, v ∈ P ↔ v ∈ lattice ∧ 1 < ‖v‖ ∧ ‖v‖ ≤ R) :
    (∑ v ∈ P, (V (dist (u v) x) - V ‖v‖)) - tailCost V X x (B * α) R ≤
      (∑ y ∈ outerSites α X x, V (dist x y)) - (2 * bulk V + 12) := by
  have hin (v) (hv : v ∈ P) : v ∈ latticePatch (40 * R) := by
    obtain ⟨h, _, h'⟩ := (hP v).mp hv
    exact ⟨h, Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith)⟩
  have hsub : P.image u ⊆ outerSites α X x := by
    apply Finset.image_subset_iff.mpr
    intro v hv
    exact (chart_outer_iff hu (by linarith) (hin v hv)).mpr ((hP v).mp hv).2.1
  have hcov := image_covers hu (by linarith)
    (fun v hl h h' => (hP v).mpr ⟨hl, h, h'⟩)
  have h := truncated_row (δ := B * α) (R := R) h1 hs hsub
    (fun y hy hn => by simpa only [ite_eq_right (not_lt.mpr hr)] using hcov y hy hn)
  have hi : Set.InjOn u (P : Set Point) := hu.2.2.2.1.mono (fun v hv => (hin v hv).2)
  rw [ite_eq_right (not_lt.mpr hr), ideal_finite hP, Finset.sum_image hi] at h
  rw [Finset.sum_sub_distrib]
  simpa only [dist_comm x] using h

private theorem collar_truncated_row {α δ R : ℝ} {V : ℝ → ℝ} {X : Finset Point} {x : Point}
    (hr : R < 2) (h1 : V 1 ≤ -1) (hs : Summable (fun v : Vec => V ‖v.val‖)) :
    middleDifference V α X x - tailCost V X x δ R ≤
      (∑ y ∈ outerSites α X x, V (dist x y)) - (2 * bulk V + 12) := by
  let F := X.filter fun y => 1 + α < dist x y ∧ dist x y ≤ Real.sqrt (7 / 2)
  have hsub : F ⊆ outerSites α X x := by
    intro y hy
    obtain ⟨h, h', _⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨h, h'⟩
  have hcov (y) (hy : y ∈ outerSites α X x) (hn : y ∉ F) :
      Real.sqrt (7 / 2) < dist x y := by
    obtain ⟨h, h'⟩ := Finset.mem_filter.mp hy
    exact lt_of_not_ge fun hq => hn (Finset.mem_filter.mpr ⟨h, h', hq⟩)
  have h := truncated_row (δ := δ) (R := R) h1 hs hsub
    (fun y hy hn => by simpa only [ite_eq_left hr] using hcov y hy hn)
  rw [ite_eq_left hr] at h
  exact h

open Classical in
private theorem outer_row {α B L : ℝ} {V : ℝ → ℝ} {X S : Finset Point} {x : Point}
    {u : Point → Point}
    (h1 : V 1 ≤ -1) (hs : Summable (fun v : Vec => V ‖v.val‖))
    (hu : 2 ≤ chartRadius α L X x → chart α (40 * chartRadius α L X x) B X x u)
    (hS : (S : Set Point) ⊆ lattice)
    (hall : ∀ v ∈ lattice, retained α L X x v → v ∈ S) :
    (if chartRadius α L X x < 2 then middleDifference V α X x else 0) +
        (∑ v ∈ S, if retained α L X x v then V (dist (u v) x) - V ‖v‖ else 0) -
        tailCost V X x (B * α) (chartRadius α L X x) ≤
      (∑ y ∈ outerSites α X x, V (dist x y)) - (2 * bulk V + 12) := by
  rcases lt_or_ge (chartRadius α L X x) 2 with hr | hr
  · have hn (v) (_ : v ∈ S) : ¬ retained α L X x v := fun h => (not_le.mpr hr) h.1
    rw [ite_eq_left hr, Finset.sum_ite_of_false hn, Finset.sum_const_zero, add_zero]
    exact collar_truncated_row hr h1 hs
  · rw [ite_eq_right (not_lt.mpr hr), zero_add, ← Finset.sum_filter]
    apply chart_truncated_row (hu hr) hr h1 hs
    intro v
    rw [Finset.mem_filter]
    exact ⟨fun h => ⟨hS h.1, h.2.2⟩,
      fun h => ⟨hall v h.1 ⟨hr, h.2⟩, hr, h.2⟩⟩

private theorem split_energy {α : ℝ} (hα : 0 ≤ 1 + α) (V : ℝ → ℝ) (X : Finset Point) :
    2 * energy V X = (∑ x ∈ X, ∑ y ∈ contacts α X x, V (dist x y)) +
      ∑ x ∈ X, ∑ y ∈ outerSites α X x, V (dist x y) := by
  have he : X.offDiag = (X ×ˢ X).filter (fun e => e.2 ≠ e.1) := by
    ext e
    simp [ne_comm, and_assoc]
  rw [energy, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), he, Finset.sum_filter,
    Finset.sum_product, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [contacts, outerSites, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : y = x
  · subst y
    simp [not_lt.mpr hα]
  · rcases le_or_gt (dist x y) (1 + α) with he | he
    · simp [h, he, not_lt.mpr he]
    · simp [h, he, not_le.mpr he]

open Classical in
/-- P34–37. Separate contacts, collar middle energies and retained long bonds.
The omitted mass is bounded by a constant times α per bad site. -/
theorem energyRows (hd : degreeClaim) (B : ℝ) (hB : 0 < B) (κ : ℝ) (hκ : 0 < κ) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ α L : ℝ, 0 < α → α < min a (1 / 10) → 16 < L →
      ∀ V : ℝ → ℝ, admissible κ α V → ∀ X : Finset Point, X.Nonempty → separated α X →
      ∀ u : Point → Point → Point,
        (∀ x ∈ X, 2 ≤ chartRadius α L X x →
          chart α (40 * chartRadius α L X x) B X x (u x)) →
        ∀ S : Finset Point, (S : Set Point) ⊆ lattice →
        (∀ x ∈ X, ∀ v ∈ lattice, retained α L X x v → v ∈ S) →
        missing α X + 2 * κ * strain α X +
          deriv V 1 * (∑ x ∈ X, ∑ y ∈ contacts α X x, (dist x y - 1)) +
          (∑ x ∈ collar α L X, middleDifference V α X x) +
          (∑ x ∈ X, ∑ v ∈ S, if retained α L X x v then
            V (dist (u x v) x) - V ‖v‖ else 0) - C * α * (bad α L X).card ≤
            2 * (energy V X - X.card * bulk V) := by
  obtain ⟨a, C, ha, hC, ho⟩ := omittedOfDegree hd κ B hκ hB
  obtain ⟨_, _, _, _, hs⟩ := latticeSumProof κ hκ
  refine ⟨a, C, ha, hC, ?_⟩
  intro α L hα hsmall hL V hV X hX hsep u hu S hS hall
  have ht := (lt_min_iff.mp hsmall).2
  have hv := (hs α hα ht V hV).1
  have hc := (cancellation κ α hκ hα ht V hV).2 X hsep
  have htail := (ho α hα hsmall V hV L hL X hX hsep).2
  have hrow := Finset.sum_le_sum (s := X) fun x hx =>
    outer_row hV.2.2.1.le hv (hu x hx) hS
      (hall x hx)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hrow
  rw [collar]
  linarith only [hrow, htail, hc, split_energy (by positivity : 0 ≤ 1 + α) V X]

end Fcc
