module

public import FccPeriodCost
public import FccCharts

/-!
P42. Restrict a quiet translate to a closed ball. No contact is lost in the interior,
even after decreasing the cutoff. The chart theorem then gives approximate distance
preservation on arbitrarily large lattice patches. At fixed radius both the source and
target are finite, so one restriction works for arbitrarily small errors.
-/

public section

open Filter Metric
open scoped Topology

namespace Fcc

private theorem quiet_width {α L β : ℝ} {Y : Finset Point} {x : Point}
    (hx : quietSite α L β Y x) : 1 - β < 1 + α := by
  have hn : 12 ≤ (contacts α Y x).card :=
    le_of_not_gt (fun hd => hx.2.1 (Finset.mem_filter.mpr ⟨hx.1, hd⟩))
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 12) hn)
  have hle := (Finset.mem_filter.mp hz).2.2
  linarith [(abs_lt.mp (hx.2.2.2 z hz)).1]

private theorem quiet_dist {α L β : ℝ} {Y : Finset Point} {x y : Point}
    (hx : quietSite α L β Y x) (hy : y ∈ Y) (hne : y ≠ x) :
    1 - β < dist x y := by
  rcases le_or_gt (dist x y) (1 + α) with h | h
  · have he := hx.2.2.2 y (Finset.mem_filter.mpr ⟨hy, hne, h⟩)
    linarith [(abs_lt.mp he).1]
  · exact (quiet_width hx).trans h

/-- A quiet copy of each pair gives the packing separation, prior to any chart argument. -/
theorem quietCopies_spaced {P : Set Point} {α L : ℝ}
    (hq : quietCopies P α L) : spaced P := by
  intro x hx y hy hne
  have hsub : (↑({x, y} : Finset Point) : Set Point) ⊆ P := by
    simp [Set.insert_subset_iff, hx, hy]
  obtain ⟨Y, d, _, hY⟩ := hq _ hsub (1 / 10) (by norm_num)
  have he := quiet_dist (hY x (by simp)) (hY y (by simp)).1
    (fun h => hne (add_right_cancel h).symm)
  rw [dist_add_right] at he
  linarith

private theorem quiet_contacts {α β L R : ℝ} {Y : Finset Point} {x y : Point}
    (hb : ∀ z ∈ Y, dist z x ≤ R → dist y z ≤ 1 + β → dist y z ≤ 1 + α)
   (hy : quietSite α L β Y y) (hr : dist y x + (1 + α) ≤ R) :
    contacts β (Y.filter fun z => dist z x ≤ R) y = contacts α Y y := by
  ext z
  simp only [contacts, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hz, hzx⟩, hne, hd⟩
    exact ⟨hz, hne, hb z hz hzx hd⟩
  · rintro ⟨hz, hne, hd⟩
    have h := hy.2.2.2 z (Finset.mem_filter.mpr ⟨hz, hne, hd⟩)
    refine ⟨⟨hz, ?_⟩, hne, by linarith [(abs_lt.mp h).2]⟩
    linarith [dist_triangle z y x, dist_comm z y]

private theorem good_of_no_defect {α R D : ℝ} {Y : Finset Point} {x y : Point}
    (hy : y ∈ Y) (hd : dist y x + D ≤ R)
    (hq : ∀ z ∈ Y, dist z x ≤ R → z ∉ deficient α Y) :
    y ∈ good α D Y := by
  refine Finset.mem_filter.mpr ⟨hy, fun z hz => ?_⟩
  by_contra! h
  have hr : dist z x ≤ R := by linarith [dist_triangle z y x, dist_comm z y]
  exact (hq z (Finset.mem_filter.mp hz).1 hr) hz

private theorem quiet_bad {α L β R K U : ℝ} {Y : Finset Point} {x : Point}
    (hb : ∀ y ∈ Y, dist y x ≤ R → ∀ z ∈ Y, dist z x ≤ R →
      dist y z ≤ 1 + β → dist y z ≤ 1 + α)
    (hq : ∀ z ∈ Y, dist z x ≤ R → quietSite α L β Y z)
    (hL : U + L ≤ R) (hK : U + |K| + (1 + α) ≤ R) :
    ∀ y ∈ bad β K (Y.filter fun z => dist z x ≤ R), U ≤ dist y x := by
  let X := Y.filter fun z => dist z x ≤ R
  have hi (z) (hz : z ∈ X) : quietSite α L β Y z :=
    hq z (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2
  have hd (z) (hz : z ∈ X) (hr : dist z x ≤ U + |K|) : z ∉ deficient β X := by
    intro h
    have he : contacts β X z = contacts α Y z :=
      quiet_contacts (hb z (hi z hz).1 (Finset.mem_filter.mp hz).2) (hi z hz) (by linarith)
    have hlt := (Finset.mem_filter.mp h).2
    rw [he] at hlt
    exact (hi z hz).2.1 (Finset.mem_filter.mpr ⟨(hi z hz).1, hlt⟩)
  intro y hy
  obtain ⟨hy, hbad⟩ := Finset.mem_filter.mp hy
  by_contra! h
  have hg : y ∈ good β K X := good_of_no_defect hy (by linarith [le_abs_self K]) hd
  have hhex : hexType β X y = 1 := hbad.resolve_left (not_not.mpr hg)
  have he : contacts β X y = contacts α Y y :=
    quiet_contacts (hb y (hi y hy).1 (Finset.mem_filter.mp hy).2) (hi y hy)
      (by linarith [abs_nonneg K])
  unfold hexType at hhex
  rw [he] at hhex
  have hg' : y ∈ good α L Y := good_of_no_defect (hi y hy).1
    (by linarith) (fun z hz hr => (hq z hz hr).2.1)
  exact (hi y hy).2.2.1 hg' hhex

private theorem quiet_ball {P : Set Point} {α L : ℝ}
    (hq : quietCopies P α L) {β : ℝ} (hb : 0 < β) (x : Point) (R : ℝ) :
    ∃ (Y : Finset Point) (d : Point), (∀ y ∈ Y, y - d ∈ P) ∧
      (∀ z ∈ Y, dist z (x + d) ≤ R → quietSite α L β Y z) ∧
      ∀ y ∈ P, dist y x ≤ R → y + d ∈ Y := by
  obtain ⟨_, _, hpack⟩ := packingProof.1
  have hf : (P ∩ closedBall x R).Finite := by
    rcases lt_or_ge R 0 with h | h
    · simp [closedBall_eq_empty.mpr h]
    exact (hpack P (quietCopies_spaced hq) x R h).1
  have hS : (↑hf.toFinset : Set Point) ⊆ P := by
    rw [Set.Finite.coe_toFinset]
    exact Set.inter_subset_left
  obtain ⟨Y, d, hY, ht⟩ := hq _ hS β hb
  have hi (y) (hy : y ∈ P) (hd : dist y x ≤ R) : quietSite α L β Y (y + d) :=
    ht y (hf.mem_toFinset.mpr ⟨hy, mem_closedBall.mpr hd⟩)
  refine ⟨Y, d, hY, ?_, fun y hy hd => (hi y hy hd).1⟩
  intro z hz hd
  have h : dist (z - d) x ≤ R := by
    rw [← dist_add_right (z - d) x d, sub_add_cancel]
    exact hd
  simpa only [sub_add_cancel] using hi (z - d) (hY z hz) h

private theorem quiet_nonneg {P : Set Point} {α L : ℝ} (hq : quietCopies P α L)
    {x : Point} (hx : x ∈ P) : 0 ≤ α := by
  by_contra! hn
  have hs : (↑({x} : Finset Point) : Set Point) ⊆ P := by simp [hx]
  obtain ⟨Y, d, _, hy⟩ := hq _ hs (-α) (by linarith)
  linarith [quiet_width (hy x (by simp))]

private theorem contact_tolerance {S : Set Point} (hS : S.Finite) {α : ℝ} (hα : 0 ≤ α) :
    ∀ᶠ β in 𝓝 (0 : ℝ), ∀ y ∈ S, ∀ z ∈ S, dist y z ≤ 1 + β → dist y z ≤ 1 + α := by
  simp only [eventually_all_finite hS]
  intro y _ z _
  rcases le_or_gt (dist y z) (1 + α) with h | h
  · exact Eventually.of_forall fun _ _ => h
  filter_upwards [eventually_lt_nhds (show 0 < dist y z - 1 by linarith)] with β hb
  intro h'
  linarith

private theorem exact_tolerance {D S : Set Point} (hD : D.Finite) (hS : S.Finite) (C : ℝ) :
    ∀ᶠ β in 𝓝 (0 : ℝ), ∀ z ∈ D, ∀ w ∈ D, ∀ y ∈ S, ∀ v ∈ S,
      |dist y v - dist z w| ≤ C * β * dist z w → dist y v = dist z w := by
  simp only [eventually_all_finite hD, eventually_all_finite hS]
  intro z _ w _ y _ v _
  by_cases h : dist y v = dist z w
  · exact Eventually.of_forall fun _ _ => h
  have hp := abs_pos.mpr (sub_ne_zero.mpr h)
  have ht := ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).const_mul C).mul_const (dist z w)
  filter_upwards [ht.eventually_lt_const (u := |dist y v - dist z w|) (by simpa using hp)] with β hb
  exact fun hd => (not_lt_of_ge hd hb).elim

private theorem chart_precise {P : Set Point} {x d : Point} {T R β C : ℝ}
    (hr : T / 4 ≤ R) {X : Finset Point} {u : Point → Point} (hu : chart β T C X (x + d) u)
    (hsub : ∀ y ∈ X, y - d ∈ P ∩ closedBall x R)
    (hfull : ∀ y ∈ P, dist y x ≤ R → y + d ∈ X)
    (he : ∀ z ∈ latticePatch T, ∀ w ∈ latticePatch T, ∀ y ∈ P ∩ closedBall x R,
      ∀ v ∈ P ∩ closedBall x R, |dist y v - dist z w| ≤ C * β * dist z w →
        dist y v = dist z w) :
    ∃ f : Point → Point, f 0 = x ∧ Set.MapsTo f (latticePatch T) P ∧
      (∀ z ∈ latticePatch T, ∀ w ∈ latticePatch T, dist (f z) (f w) = dist z w) ∧
      P ∩ closedBall x (T / 4) ⊆ f '' latticePatch T := by
  obtain ⟨h0, hconstruction, _, _, herr, _, hcover⟩ := hu
  have hmem (z) (hz : z ∈ latticePatch T) : u z - d ∈ P ∩ closedBall x R := by
    apply hsub
    refine hconstruction.1 ⟨hz.1, mem_ball.mpr ?_⟩
    linarith [mem_ball.mp hz.2, dist_nonneg (x := z) (y := 0)]
  refine ⟨fun z => u z - d, by simp [h0], fun z hz => (hmem z hz).1, ?_, ?_⟩
  · intro z hz w hw
    refine he _ hz _ hw _ (hmem z hz) _ (hmem w hw) ?_
    rw [dist_sub_right]
    exact herr z hz.2 w hw.2
  · rintro y ⟨hy, hd⟩
    have h := mem_closedBall.mp hd
    obtain ⟨z, hz, heq⟩ := hcover (a := y + d)
      ⟨hfull y hy (h.trans hr), mem_closedBall.mpr (by rwa [dist_add_right])⟩
    exact ⟨z, hz, by simp [heq]⟩

/-- Rigidity on a finite patch follows from approximate charts at a fine enough scale.
The exact map still covers all crystal sites in the inner closed ball. -/
theorem quiet_exact_patch (hc : chartClaim) {P : Set Point} {α L : ℝ}
    (hq : quietCopies P α L) {x : Point} (hx : x ∈ P) {T : ℝ} (ht : 10 ≤ T) :
    ∃ f : Point → Point, f 0 = x ∧ Set.MapsTo f (latticePatch T) P ∧
      (∀ z ∈ latticePatch T, ∀ w ∈ latticePatch T, dist (f z) (f w) = dist z w) ∧
      P ∩ closedBall x (T / 4) ⊆ f '' latticePatch T := by
  obtain ⟨K, a, C, _, ha, _, _, hchart⟩ := hc
  have hα := quiet_nonneg hq hx
  let R := 100 * T + |K| + |L| + (1 + α)
  have hr : T / 4 ≤ R := by unfold R; linarith [abs_nonneg K, abs_nonneg L]
  have hr0 : 0 ≤ R := by linarith
  obtain ⟨_, _, hpack⟩ := packingProof.1
  have hp := (hpack P (quietCopies_spaced hq) x R hr0).1
  have hd : (latticePatch T).Finite :=
    (hpack lattice latticeSpaced 0 T (by linarith)).1.subset
      (Set.inter_subset_inter Set.Subset.rfl ball_subset_closedBall)
  have he := exact_tolerance hd hp C
  have hs := (eventually_lt_nhds ha).and ((contact_tolerance hp hα).and he)
  obtain ⟨β, hb, ha', htol, ht'⟩ := (eventually_mem_nhdsWithin.and
    (hs.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0)))).exists
  change 0 < β at hb
  obtain ⟨Y, d, hY, hi, hf⟩ := quiet_ball hq hb x R
  let X := Y.filter fun y => dist y (x + d) ≤ R
  have hm (y) (hy : y ∈ P) (h : dist y x ≤ R) : y + d ∈ X :=
    Finset.mem_filter.mpr ⟨hf y hy h, by rwa [dist_add_right]⟩
  have hsep : separated β X := by
    intro y hy z hz hne
    obtain ⟨hy, hr'⟩ := Finset.mem_filter.mp hy
    exact quiet_dist (hi y hy hr') (Finset.mem_filter.mp hz).1 hne.symm
  have hsub (y) (hy : y ∈ Y) (h : dist y (x + d) ≤ R) : y - d ∈ P ∩ closedBall x R := by
    refine ⟨hY y hy, mem_closedBall.mpr ?_⟩
    rwa [← dist_add_right (y - d) x d, sub_add_cancel]
  have hb' (y) (hy : y ∈ Y) (hy' : dist y (x + d) ≤ R)
      (z) (hz : z ∈ Y) (hz' : dist z (x + d) ≤ R) := by
    simpa only [dist_sub_right] using htol _ (hsub _ hy hy') _ (hsub _ hz hz')
  obtain ⟨u, hu⟩ := hchart β hb ha' X hsep _ (hm x hx (by simpa)) T ht
    (quiet_bad hb' hi (by unfold R; linarith [le_abs_self L, abs_nonneg K])
      (by unfold R; linarith [abs_nonneg L]))
  exact chart_precise hr hu
    (fun y hy => hsub y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2) hm ht'

end Fcc
