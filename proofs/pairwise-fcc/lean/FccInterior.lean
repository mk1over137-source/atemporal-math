module

public import FccRootNear

/-! P32. Exact interior coefficient at every physical contact. -/

public section

open scoped Classical

namespace Fcc

private theorem moveRoot {B r α L U : ℝ} {E : Point → Finset Edge} {c : Point → Edge → ℝ}
    {X : Finset Point} {y z d : Point} {u w : Point → Point} (hf : family B E c)
    (hr : 1 < r) (S : Finset Point) (hS : (S : Set Point) = {v ∈ lattice | ‖v‖ = r})
    (hd : ‖d‖ = 1) (hz : ‖z‖ ≤ 6 * r) (hc : chart α U B X y w) (hU : 40 * r ≤ U)
    (ha : 3 * r ≤ chartRadius α L X (w z))
    (hm : ∃ R : OrthogonalMap, R '' lattice = lattice ∧
      ∀ p ∈ lattice, ‖p‖ ≤ 3 * r → u p = w (z + R p)) :
    (∑ v ∈ S, if retained α L X (w z) v then emitted E c u v s(y, w d) else 0) =
      ∑ v ∈ S, emitted E c (fun t => z + t) v s(0, d) := by
  obtain ⟨R, hR, hu⟩ := hm
  have hret (v : Point) (hv : v ∈ S) : retained α L X (w z) v := by
    have h := ((Set.ext_iff.mp hS v).mp hv).2
    exact ⟨by linarith, by linarith, by linarith⟩
  have h := emitted_transition hf hr S hS hd hz
    (hc.2.2.2.1.mono (Metric.ball_subset_ball hU)) R hR hu
  rw [hc.1] at h
  rw [Finset.sum_ite_of_true hret]
  exact h

private theorem chartDepth {α L B r U : ℝ} {X : Finset Point} {w : Point → Point}
    {y z : Point} (hr : 1 < r) (hb : B * α ≤ 1 / 10)
    (hne : (bad α L X).Nonempty) (hdeep : ∀ b ∈ bad α L X, 40000 * r ≤ dist y b)
    (hw : chart α U B X y w) (hu : 40 * r ≤ U) (hz : ‖z‖ ≤ 6 * r) :
    3 * r ≤ chartRadius α L X (w z) := by
  have hd := (abs_le.mp (chartRadiusError hw (v := z) (by linarith))).2
  rw [dist_comm] at hd
  apply radius_lower hne
  intro b h
  linarith [hdeep b h, dist_triangle y (w z) b, mul_le_mul_of_nonneg_right hb (norm_nonneg z)]

/-- For a deep target, compare all roots at once in one endpoint's chart. -/
private theorem interiorAt {α L B r : ℝ} {U : ℝ} {X : Finset Point} {y d : Point}
    {w : Point → Point} {u : Point → Point → Point}
    {E : Point → Finset Edge} {c : Point → Edge → ℝ} (hf : family B E c)
    (hb : B * α ≤ 1 / 10) (hr : 1 < r)
    (S : Finset Point) (hS : (S : Set Point) = {v ∈ lattice | ‖v‖ = r})
    (hB : (bad α L X).Nonempty) (hdeep : ∀ b ∈ bad α L X, 40000 * r ≤ dist y b)
    (hu : ∀ x ∈ X, 2 ≤ chartRadius α L X x → chart α (40 * chartRadius α L X x) B X x (u x))
    (hw : chart α U B X y w) (hU : 40 * r ≤ U) (hd : d ∈ star lattice 0)
    (hm : ∀ z ∈ lattice, ‖z‖ ≤ 6 * r → w z ∈ X → 3 * r ≤ chartRadius α L X (w z) →
      ∃ R : OrthogonalMap, R '' lattice = lattice ∧
        ∀ p ∈ lattice, ‖p‖ ≤ 3 * r → u (w z) p = w (z + R p)) :
    received α L X E c u S s(y, w d) = (S.card : ℝ) * r / 6 := by
  have hd' : ‖d‖ = 1 := by simpa using hd.2
  have he : unitBond s(0, d) := ⟨0, ⟨0, by simp, by ext; simp [grid]⟩,
    d, hd.1, by rwa [sub_zero], rfl⟩
  have hmaps (z : Point) (hz : z ∈ lattice) (hn : ‖z‖ ≤ 6 * r) : w z ∈ X :=
    hw.2.1.1 (show z ∈ latticePatch (6 * U + 2) from
      ⟨hz, by rw [Metric.mem_ball, dist_zero_right]; linarith⟩)
  unfold received
  refine sumAcrossPatch hr (idealProof B E c hf r S hr hS _ he)
    (idealRootNear hf hr S hS) hmaps (hw.2.2.2.1.mono (Metric.ball_subset_ball hU)) ?_ ?_
  · exact fun x hx => actualRootNear hf hb hr S hS hU hw hx (hu x hx)
  intro z hz
  have ha := chartDepth hr hb hB hdeep hw hU hz
  exact moveRoot hf hr S hS hd' hz hw hU ha
    (hm _ z.property hz (hmaps _ z.property hz) ha)

/-- P32, conditional on the local transition theorem. Each target and its
neighbours use only the one chart chosen at each active atom. -/
theorem interiorOfOverlap (ho : overlapClaim) :
    ∃ a : ℝ, 0 < a ∧ ∀ (B : ℝ) (E : Point → Finset Edge) (c : Point → Edge → ℝ),
      family B E c → ∀ α L : ℝ, 0 < α → 0 < B → B * α < a →
      ∀ X : Finset Point, (bad α L X).Nonempty → ∀ u : Point → Point → Point,
        (∀ x ∈ X, 2 ≤ chartRadius α L X x →
          chart α (40 * chartRadius α L X x) B X x (u x)) →
        ∀ (r : ℝ) (S : Finset Point), 1 < r → (S : Set Point) = {v ∈ lattice | ‖v‖ = r} →
          ∀ e ∈ actualEdges α X, deepEdge (bad α L X) r e →
            received α L X E c u S e = (S.card : ℝ) * r / 6 := by
  obtain ⟨a, ha, hm⟩ := patchTransition ho
  refine ⟨min a (1 / 10), by positivity, ?_⟩
  intro B E c hf α L hα hB hb X hne u hu r S hr hS e he hdeep
  obtain ⟨⟨y, p⟩, hp, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨hy, hpX, hnt⟩ := Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1
  have hcont : p ∈ contacts α X y :=
    Finset.mem_filter.mpr ⟨hpX, hnt.symm, (Finset.mem_filter.mp hp).2⟩
  have hdy := hdeep y (by simp)
  have hrad : 4 * r ≤ chartRadius α L X y :=
    radius_lower hne fun z hz => by linarith [hdy z hz]
  have H := hu y hy (by linarith)
  have hzero : (0 : Point) ∈ lattice := ⟨0, by simp, by ext; simp [grid]⟩
  have hi := inner_of_margin hzero (T := 40 * chartRadius α L X y)
    (by rw [norm_zero]; linarith)
  have hct : p ∈ (contacts α X (u y 0) : Set Point) := by rwa [H.1]
  obtain ⟨d, hd, hdp⟩ := (H.2.2.2.2.2.1 0 hi).2.2 hct
  change received α L X E c u S s(y, p) = _
  rw [← hdp]
  obtain ⟨ha', ht⟩ := lt_min_iff.mp hb
  refine interiorAt hf ht.le hr S hS hne hdy hu H (by linarith) hd ?_
  intro z hz hz' hx hactive
  exact hm α _ _ B r hα hB ha' hr (by linarith) (by linarith) X _ y _ _
    (hu _ hx (by linarith)) H z hz hz' rfl

end Fcc
