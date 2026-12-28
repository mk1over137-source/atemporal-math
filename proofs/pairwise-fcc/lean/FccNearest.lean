module

public import FccCharts
public import FccEstimates
import FccMove
import FccExposure
import Mathlib.Analysis.Normed.Affine.Convex

/-! P21. A nearest full star rules out an uncovered atom by boundary exposure. -/

public section

namespace Fcc

/-- Translation identifies every lattice star with the first shell. -/
theorem latticeStarCard {z : Point} (hz : z ∈ lattice) : (star lattice z).ncard = 12 := by
  have he : star lattice z = (fun w => w + z) '' {w ∈ lattice | ‖w‖ = 1} := by
    ext w
    constructor
    · intro hw
      exact ⟨w - z, ⟨sub_mem_lattice hw.1 hz, (dist_eq_norm w z).symm.trans hw.2⟩,
        sub_add_cancel _ _⟩
    · rintro ⟨v, ⟨hv, hv'⟩, rfl⟩
      exact ⟨add_mem_lattice hv hz, by simpa using hv'⟩
  rw [he, Set.ncard_image_of_injective _ (add_left_injective z)]
  exact shellCount.2.2.1

/-- A nearest centre to a point outside a union of balls touches its boundary.
The segment to the exterior point witnesses this even when nearest centres tie. -/
private theorem nearestBoundary {Y : Finset Point} {y p : Point} (hy : y ∈ Y)
    (hmin : ∀ v ∈ Y, dist y p ≤ dist v p) (hp : p ∉ ballUnion Y) :
    ∃ b ∈ frontier (ballUnion Y), dist y b = 1 := by
  have hmem : y ∈ ballUnion Y := Set.mem_iUnion₂.mpr
    ⟨y, hy, Metric.mem_closedBall_self zero_le_one⟩
  have hpart : segment ℝ y p ⊆ closure (ballUnion Y) ∪ (interior (ballUnion Y))ᶜ := by
    intro q _
    by_cases h : q ∈ ballUnion Y
    · exact Or.inl (subset_closure h)
    · exact Or.inr fun hi => h (interior_subset hi)
  obtain ⟨b, hb, hf⟩ := isPreconnected_closed_iff.mp (convex_segment y p).isPreconnected
    _ _ isClosed_closure isOpen_interior.isClosed_compl hpart
    ⟨y, left_mem_segment ℝ _ _, subset_closure hmem⟩
    ⟨p, right_mem_segment ℝ _ _, fun h => hp (interior_subset h)⟩
  obtain ⟨⟨s, hs, he⟩, hout⟩ := frontier_ballUnion (X := Y) (y := b) hf
  refine ⟨b, hf, le_antisymm ?_ (hout y hy)⟩
  linarith [dist_add_dist_of_mem_segment hb, hmin s hs, dist_triangle s b p]

private theorem nearestMember {α : ℝ} {X Y : Finset Point} {y p : Point}
    (hα : 0 ≤ α) (hp : p ∈ X) (hy : y ∈ Y) (hmin : ∀ v ∈ Y, dist y p ≤ dist v p)
    (hsub : contacts α X y ⊆ Y) (hfull : 12 ≤ (contacts α X y).card)
    (hexp : ∀ b ∈ frontier (ballUnion Y), dist y b = 1 → y ∈ deficient α Y) :
    p ∈ Y := by
  by_cases he : p = y
  · exact he.symm ▸ hy
  by_cases hin : p ∈ ballUnion Y
  · obtain ⟨v, hv, hd⟩ := Set.mem_iUnion₂.mp hin
    rw [Metric.mem_closedBall, dist_comm] at hd
    exact hsub (Finset.mem_filter.mpr
      ⟨hp, he, (hmin v hv).trans (hd.trans (le_add_of_nonneg_right hα))⟩)
  obtain ⟨b, hb, heq⟩ := nearestBoundary hy hmin hin
  have hle : contacts α X y ⊆ contacts α Y y :=
    fun _ hz => Finset.mem_filter.mpr ⟨hsub hz, (Finset.mem_filter.mp hz).2⟩
  have hlt := (Finset.mem_filter.mp (hexp b hb heq)).2
  exact (hlt.not_ge (hfull.trans (Finset.card_le_card hle))).elim

private theorem nearestStar {α : ℝ} {X : Finset Point} {u : Point → Point} {z : Point}
    (hz : z ∈ lattice) (hi : Set.InjOn u (star lattice z))
    (hm : Set.MapsTo u (star lattice z) (contacts α X (u z)))
    (hd : (contacts α X (u z)).card ≤ 12) :
    Set.BijOn u (star lattice z) (contacts α X (u z)) := by
  have hcard : ((contacts α X (u z)) : Set Point).ncard ≤ (u '' star lattice z).ncard := by
    rw [Set.ncard_coe_finset, hi.ncard_image, latticeStarCard hz]
    exact hd
  rw [← Set.eq_of_subset_of_ncard_le hm.image_subset hcard]
  exact hi.bijOn_image

private theorem nearestSite {T : ℝ} {u : Point → Point} {Y : Finset Point} {p : Point}
    (hT : 9 / 4 < T) (hy : (Y : Set Point) = u '' latticePatch T)
    (hlow : ∀ z ∈ latticePatch T, (9 / 10) * ‖z‖ ≤ dist (u z) (u 0))
    (hp : p ∈ Metric.closedBall (u 0) (T / 4)) :
    ∃ z, innerSite T z ∧ u z ∈ Y ∧ ∀ v ∈ Y, dist (u z) p ≤ dist v p := by
  have hzero : (0 : Point) ∈ latticePatch T :=
    ⟨⟨0, by simp, by ext; simp [grid]⟩, Metric.mem_ball_self (by linarith)⟩
  have hxY : u 0 ∈ Y := hy.symm.subset ⟨0, hzero, rfl⟩
  obtain ⟨y, hyY, hmin⟩ := Finset.exists_min_image Y (fun v => dist v p) ⟨u 0, hxY⟩
  obtain ⟨z, hz, rfl⟩ := hy.subset hyY
  refine ⟨z, inner_of_margin hz.1 ?_, hyY, hmin⟩
  have hxp : dist (u 0) p ≤ T / 4 := by rw [dist_comm]; exact Metric.mem_closedBall.mp hp
  linarith [hmin (u 0) hxY, dist_triangle_right (u z) (u 0) p, hlow z hz]

/-- P21. The root, construction and P20 estimates suffice for a chart once P08 holds. -/
theorem chartOfConstruction (hd : degreeClaim) :
    ∃ a : ℝ, 0 < a ∧ ∀ {α T C : ℝ} {X : Finset Point} {x : Point} {u : Point → Point},
      0 < α → α < a → C * α < 1 / 10 → 10 ≤ T → separated α X →
      u 0 = x → construction α T C X u → ballEstimates α T C u →
      (∀ z ∈ Metric.ball (0 : Point) T, ∀ w ∈ Metric.ball (0 : Point) T,
        |dist (u z) (u w) - dist z w| ≤ C * α * dist z w) →
      chart α T C X x u := by
  obtain ⟨b, hb, hexp⟩ := exposureOfDegree hd
  obtain ⟨c, hc, hdeg⟩ := hd
  refine ⟨min (min b c) (1 / 10), lt_min (lt_min hb hc) (by norm_num), ?_⟩
  intro α T C X x u hα ha hC hT hX hx hu hball hdist
  obtain ⟨hbc, hten⟩ := lt_min_iff.mp ha
  obtain ⟨hαb, hαc⟩ := lt_min_iff.mp hbc
  have hlow (z : Point) (hz : z ∈ Metric.ball (0 : Point) T)
      (w : Point) (hw : w ∈ Metric.ball (0 : Point) T) :
      (9 / 10) * dist z w ≤ dist (u z) (u w) := by
    linarith [(abs_le.mp (hdist z hz w hw)).1, mul_le_mul_of_nonneg_right hC.le
      (dist_nonneg (x := z) (y := w))]
  have hi : Set.InjOn u (Metric.ball 0 T) := by
    intro z hz w hw he
    have h := hlow z hz w hw
    rw [he, dist_self] at h
    exact dist_le_zero.mp (by linarith)
  have hsub : latticePatch T ⊆ latticePatch (6 * T + 2) :=
    fun _ hz => ⟨hz.1, Metric.ball_subset_ball (by linarith) hz.2⟩
  have hm : Set.MapsTo u (latticePatch T) X := fun _ hz => hu.1 (hsub hz)
  have hstar (z : Point) (hz : innerSite T z) :
      Set.BijOn u (star lattice z) (contacts α X (u z)) := by
    apply nearestStar hz.1.1 (hi.mono (fun _ hw => (hz.2 hw).2))
    · exact fun _ hw => hu.2.1 z (hsub hz.1) _ ⟨hw, hsub (hz.2 hw)⟩
    · exact ((hdeg α hα (lt_min hαc hten) X hX).1 _ (hm hz.1)).1
  refine ⟨hx, hu, hball, hi, hdist, hstar, ?_⟩
  obtain ⟨Y, hy⟩ := (X.finite_toSet.subset hm.image_subset).exists_finset_coe
  have hYX : Y ⊆ X := fun _ hv => hm.image_subset (hy.subset hv)
  have hY : separated α Y := fun v hv w hw => hX v (hYX hv) w (hYX hw)
  have hl (z : Point) (hz : z ∈ latticePatch T) :
      (9 / 10) * ‖z‖ ≤ dist (u z) (u 0) := by
    simpa only [dist_zero_right] using hlow z hz.2 0 (Metric.mem_ball_self (by linarith))
  rintro p ⟨hp, hpx⟩
  rw [← hx] at hpx
  obtain ⟨z, hzinner, hyY, hmin⟩ := nearestSite (by linarith) hy hl hpx
  have hfront := (hexp α hα (lt_min hαb hten) Y ⟨u z, hyY⟩ hY).1
  have hbz := hstar z hzinner
  rw [← hy]
  refine nearestMember hα.le hp hyY hmin ?_ ?_ (fun b hb => (hfront b hb).2 _ hyY |>.2)
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := hbz.surjOn hv
    exact hy.symm.subset ⟨w, hzinner.2 hw, rfl⟩
  · rw [← Set.ncard_coe_finset, ← hbz.ncard_eq, latticeStarCard hzinner.1.1]

end Fcc
