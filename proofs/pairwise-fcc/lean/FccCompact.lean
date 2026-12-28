module

public import FccMatchRaw
import FccPacking
import Mathlib.Topology.Compactness.Compact

/-!
P09. Compactness at increasing distance from deficient sites. The strategy of
using an ultralimit and a fixed window is due to Goel, Lemma 2.1. Here the
representatives are sequences in the original finite configurations, tracked
relative to moving roots. Both exact geometric inputs remain explicit.
-/

public section

open Filter Metric Topology

namespace Fcc

private def tracksSite (U : Ultrafilter ℕ) (X : ℕ → Finset Point) (x p : ℕ → Point)
    (z : Point) : Prop :=
  (∀ᶠ i in (U : Filter ℕ), p i ∈ X i) ∧
  Tendsto (fun i => p i - x i) (U : Filter ℕ) (𝓝 z)

private def observed (U : Ultrafilter ℕ) (X : ℕ → Finset Point) (x : ℕ → Point) :
    Set Point := {z | ∃ p, tracksSite U X x p z}

variable {U : Ultrafilter ℕ} {X : ℕ → Finset Point} {x p q : ℕ → Point} {a b : Point}
    {α L : ℕ → ℝ}

private theorem observe_limit {r : ℝ} (hm : ∀ᶠ i in (U : Filter ℕ), p i ∈ X i)
    (hb : ∀ᶠ i in (U : Filter ℕ), dist (p i) (x i) ≤ r) :
    ∃ z, ‖z‖ ≤ r ∧ tracksSite U X x p z := by
  obtain ⟨z, hz, ht⟩ := isCompact_iff_ultrafilter_le_nhds.mp
    (isCompact_closedBall (0 : Point) r) (U.map fun i => p i - x i) (by
      rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
      filter_upwards [hb] with i hi
      simpa only [Set.mem_preimage, mem_closedBall, dist_zero_right, ← dist_eq_norm] using hi)
  rw [Ultrafilter.coe_map] at ht
  exact ⟨z, by simpa using hz, hm, ht⟩

private theorem represented_dist
    (hp : Tendsto (fun i => p i - x i) (U : Filter ℕ) (𝓝 a))
    (hq : Tendsto (fun i => q i - x i) (U : Filter ℕ) (𝓝 b)) :
    Tendsto (fun i => dist (p i) (q i)) (U : Filter ℕ) (𝓝 (dist a b)) := by
  simpa only [dist_sub_right] using hp.dist hq

private theorem represented_ne
    (hp : Tendsto (fun i => p i - x i) (U : Filter ℕ) (𝓝 a))
    (hq : Tendsto (fun i => q i - x i) (U : Filter ℕ) (𝓝 b))
    (hn : a ≠ b) : ∀ᶠ i in (U : Filter ℕ), p i ≠ q i := by
  filter_upwards [(represented_dist hp hq).eventually_ne (dist_ne_zero.mpr hn)] with i hi
  exact dist_ne_zero.mp hi

private theorem limit_dist (ha : Tendsto α (U : Filter ℕ) (𝓝 0))
    (hs : ∀ᶠ i in (U : Filter ℕ), separated (α i) (X i)) (hp : tracksSite U X x p a)
    (hq : tracksSite U X x q b) (hn : ∀ᶠ i in (U : Filter ℕ), p i ≠ q i) :
    1 ≤ dist a b := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub ha
  rw [sub_zero] at h
  apply le_of_tendsto_of_tendsto h (represented_dist hp.2 hq.2)
  filter_upwards [hp.1, hq.1, hn, hs] with i hi hj hk hl
  exact (hl _ hi _ hj hk).le

private theorem represented_eq (ha : Tendsto α (U : Filter ℕ) (𝓝 0))
    (hs : ∀ᶠ i in (U : Filter ℕ), separated (α i) (X i)) (hp : tracksSite U X x p a)
    (hq : tracksSite U X x q a) : ∀ᶠ i in (U : Filter ℕ), p i = q i := by
  by_contra hn
  have h := limit_dist ha hs hp hq (Ultrafilter.frequently_iff_eventually.mp
    (not_eventually.mp hn))
  norm_num at h

private theorem observed_pairwise (ha : Tendsto α (U : Filter ℕ) (𝓝 0))
    (hs : ∀ᶠ i in (U : Filter ℕ), separated (α i) (X i)) (x : ℕ → Point) :
    (observed U X x).Pairwise (fun a b => 1 ≤ dist a b) := by
  rintro _ ⟨p, hp⟩ _ ⟨q, hq⟩ hn
  exact limit_dist ha hs hp hq (represented_ne hp.2 hq.2 hn)

private theorem simultaneous_choice {β : Type} {P : ℕ → β → Prop}
    (h : ∀ᶠ i in (U : Filter ℕ), ∃ v, P i v) :
    ∃ f : ℕ → β, ∀ᶠ i in (U : Filter ℕ), P i (f i) := by
  obtain ⟨_, v, _⟩ := h.exists
  have : Nonempty β := ⟨v⟩
  choose! f hf using fun i (hi : ∃ v, P i v) => hi
  exact ⟨f, h.mono hf⟩

private theorem contact_labels (hL : Tendsto L (U : Filter ℕ) atTop)
    (hg : ∀ᶠ i in (U : Filter ℕ), x i ∈ good (α i) (L i) (X i)) (hp : tracksSite U X x p a) :
    ∃ f : ℕ → Fin 12 → Point, ∀ᶠ i in (U : Filter ℕ),
      Function.Injective (f i) ∧ ∀ j, f i j ∈ contacts (α i) (X i) (p i) := by
  apply simultaneous_choice (P := fun i (f : Fin 12 → Point) =>
    Function.Injective f ∧ ∀ j, f j ∈ contacts (α i) (X i) (p i))
  filter_upwards [hp.1, hp.2.norm.eventually (gt_mem_nhds (lt_add_one ‖a‖)),
    hL.eventually_gt_atTop (‖a‖ + 1), hg] with i hm hd hl hi
  have hc : 12 ≤ (contacts (α i) (X i) (p i)).card := by
    by_contra! hn
    have hg' := (Finset.mem_filter.mp hi).2 _ (Finset.mem_filter.mpr ⟨hm, hn⟩)
    rw [dist_comm, dist_eq_norm] at hg'
    exact (hl.trans hg').not_ge hd.le
  obtain ⟨e⟩ : Nonempty (Fin 12 ↪ ↥(contacts (α i) (X i) (p i))) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hc)
  exact ⟨fun j => e j, Subtype.val_injective.comp e.injective, fun j => (e j).property⟩

private theorem contact_limit (ha : Tendsto α (U : Filter ℕ) (𝓝 0))
    (hs : ∀ᶠ i in (U : Filter ℕ), separated (α i) (X i)) (hp : tracksSite U X x p a)
    (hc : ∀ᶠ i in (U : Filter ℕ), q i ∈ contacts (α i) (X i) (p i)) :
    ∃ b, tracksSite U X x q b ∧ dist b a = 1 := by
  have hq := hc.mono fun i hi => (Finset.mem_filter.mp hi).1
  have hd : ∀ᶠ i in (U : Filter ℕ), dist (q i) (p i) ≤ 1 + α i := by
    filter_upwards [hc] with i hi
    rw [dist_comm]
    exact (Finset.mem_filter.mp hi).2.2
  obtain ⟨b, _, hb⟩ := observe_limit (r := ‖a‖ + 3) (x := x) hq (by
    filter_upwards [hp.2.norm.eventually (gt_mem_nhds (lt_add_one ‖a‖)), hd,
      ha.eventually (gt_mem_nhds zero_lt_one)] with i hi hj hk
    rw [← dist_eq_norm] at hi
    linarith [dist_triangle (q i) (p i) (x i)])
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).add ha
  rw [add_zero] at ht
  refine ⟨b, hb, le_antisymm (le_of_tendsto_of_tendsto (represented_dist hb.2 hp.2) ht hd) ?_⟩
  exact limit_dist ha hs hb hp (hc.mono fun _ hi => (Finset.mem_filter.mp hi).2.1)

private theorem star_lower (ha : Tendsto α (U : Filter ℕ) (𝓝 0))
    (hL : Tendsto L (U : Filter ℕ) atTop) (hs : ∀ᶠ i in (U : Filter ℕ), separated (α i) (X i))
    (hg : ∀ᶠ i in (U : Filter ℕ), x i ∈ good (α i) (L i) (X i)) (hz : a ∈ observed U X x) :
    ∃ f : Fin 12 → Point, Function.Injective f ∧ Set.range f ⊆ star (observed U X x) a := by
  obtain ⟨p, hp⟩ := hz
  obtain ⟨q, hq⟩ := contact_labels hL hg hp
  choose f hf hd using fun j => contact_limit (q := fun i => q i j)
    ha hs hp (hq.mono fun _ hi => hi.2 j)
  refine ⟨f, ?_, ?_⟩
  · intro j k he
    by_contra hn
    have h := limit_dist ha hs (hf j) (hf k)
      (hq.mono fun _ hi => hi.1.ne hn)
    rw [he, dist_self] at h
    norm_num at h
  · rintro _ ⟨j, rfl⟩
    exact ⟨⟨_, hf j⟩, hd j⟩

private theorem local_finite {Y : Set Point} (hY : Y.Pairwise (fun a b => 1 ≤ dist a b))
    (z : Point) (r : ℝ) : (Y ∩ closedBall z r).Finite := by
  obtain ⟨_, _, h⟩ := packingProof.1
  exact (h Y (fun _ hu _ hv hn => (by norm_num : (9 : ℝ) / 10 ≤ 1).trans
    (hY hu hv hn)) z (max r 0) (le_max_right _ _)).1.subset
    (Set.inter_subset_inter_right _ (closedBall_subset_closedBall (le_max_left _ _)))

private theorem star_card
    (hk : ∀ S : Finset Point, (∀ x ∈ S, ‖x‖ = 1) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ dist x y) → S.card ≤ 12)
    {Y : Set Point} (z : Point) (hY : (star Y z).Pairwise (fun a b => 1 ≤ dist a b))
    (hl : ∃ f : Fin 12 → Point, Function.Injective f ∧ Set.range f ⊆ star Y z) :
    (star Y z).ncard = 12 := by
  have hf : (star Y z).Finite := (local_finite hY z 1).subset fun _ hw =>
    ⟨hw, mem_closedBall.mpr hw.2.le⟩
  apply le_antisymm
  · rw [Set.ncard_eq_toFinset_card _ hf,
      ← Finset.card_image_of_injective _ (sub_left_injective (b := z))]
    apply hk
    · intro u hu
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
      rw [← dist_eq_norm]
      exact (hf.mem_toFinset.mp hw).2
    · intro u hu v hv hn
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hv
      rw [dist_sub_right]
      exact hY (hf.mem_toFinset.mp hw) (hf.mem_toFinset.mp ht)
        (fun h => hn (congrArg (· - z) h))
  · obtain ⟨_, hi, hs⟩ := hl
    have h := Set.ncard_le_ncard hs hf
    simpa only [Set.ncard_range_of_injective hi, Nat.card_fin] using h

/-- Failure to cover a bounded physical ball would give a new limit site there. -/
private theorem observed_coverage (ha : Tendsto α (U : Filter ℕ) (𝓝 0))
    (hs : ∀ᶠ i in (U : Filter ℕ), separated (α i) (X i))
    {P : Set Point} {f : Point → ℕ → Point} {r : ℝ}
    (hf : ∀ v ∈ observed U X x, ‖v‖ ≤ r → ∃ z ∈ P, tracksSite U X x (f z) v) :
    ∀ᶠ i in (U : Filter ℕ),
      (X i : Set Point) ∩ closedBall (x i) r ⊆ (fun z => f z i) '' P := by
  by_contra hn
  have hb := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hn)
  simp only [Set.not_subset, Set.mem_inter_iff, Finset.mem_coe, mem_closedBall] at hb
  obtain ⟨q, hq⟩ := simultaneous_choice hb
  obtain ⟨v, hv, hvq⟩ := observe_limit (hq.mono fun _ h => h.1.1)
    (hq.mono fun _ h => h.1.2)
  obtain ⟨z, hz, hfz⟩ := hf v ⟨q, hvq⟩ hv
  obtain ⟨i, hi, hi'⟩ := (hq.and (represented_eq ha hs hfz hvq)).exists
  exact hi.2 ⟨z, hz, hi'⟩

private theorem observed_injection {P : Set Point} {f : Point → ℕ → Point}
    (hP : P.Finite) {A : Point → Point} (hi : Set.InjOn A P)
    (hf : ∀ z ∈ P, Tendsto (fun i => f z i - x i) (U : Filter ℕ) (𝓝 (A z))) :
    ∀ᶠ i in (U : Filter ℕ), Set.InjOn (fun z => f z i) P := by
  have h : ∀ᶠ i in (U : Filter ℕ), ∀ z ∈ P, ∀ w ∈ P, f z i = f w i → z = w := by
    rw [eventually_all_finite hP]
    intro z hz
    rw [eventually_all_finite hP]
    intro w hw
    by_cases he : z = w
    · exact Eventually.of_forall fun _ _ => he
    · filter_upwards [represented_ne (hf z hz) (hf w hw) (fun h => he (hi hz hw h))] with i hi
      exact fun heq => (hi heq).elim
  exact h.mono fun _ hi _ hz _ hw => hi _ hz _ hw

private theorem observed_closeness {ε : ℝ} (he : 0 < ε)
    (hz : ‖a‖ < 13) (hp : tracksSite U X x p a) :
    ∀ᶠ i in (U : Filter ℕ), p i ∈ (X i : Set Point) ∩ closedBall (x i) 13 ∧
      dist (p i) (x i + a) ≤ ε := by
  have h := tendsto_nhds.mp hp.2 (min ε (13 - ‖a‖)) (lt_min he (sub_pos.mpr hz))
  filter_upwards [h, hp.1] with i hi hm
  have hd : dist (p i) (x i + a) < min ε (13 - ‖a‖) := by
    simpa only [dist_eq_norm, sub_add_eq_sub_sub] using hi
  refine ⟨⟨hm, mem_closedBall.mpr ?_⟩, (lt_min_iff.mp hd).1.le⟩
  have ht := dist_triangle (p i) (x i + a) (x i)
  rw [dist_eq_norm (x i + a), add_sub_cancel_left] at ht
  linarith [(lt_min_iff.mp hd).2]

private theorem ideal_window {Y Z : Set Point} (hY : Y.Pairwise (fun a b => 1 ≤ dist a b))
    (h0 : (0 : Point) ∈ Y) {A : OrthogonalMap} (he : Y = A '' Z) :
    (Z ∩ closedBall (0 : Point) 12).Finite ∧
    (0 : Point) ∈ Z ∩ closedBall (0 : Point) 12 := by
  subst Y
  constructor
  · apply local_finite
    intro z hz w hw hn
    simpa only [A.isometry.dist_eq] using
      hY (Set.mem_image_of_mem A hz) (Set.mem_image_of_mem A hw) (A.injective.ne hn)
  · obtain ⟨z, hz, heq⟩ := h0
    have : z = 0 := A.injective (by simpa using heq)
    exact ⟨this ▸ hz, by simp⟩

private theorem observed_patch {ε : ℝ} (he : 0 < ε) (ha : Tendsto α (U : Filter ℕ) (𝓝 0))
    (hs : ∀ᶠ i in (U : Filter ℕ), separated (α i) (X i)) (hx : tracksSite U X x x 0)
    {σ : ℤ → Fin 3} {A : OrthogonalMap} (hσ : stacking σ)
    (hY : observed U X x = A '' barlow σ) :
    ∀ᶠ i in (U : Filter ℕ), ∃ P u, rawPatch ε (X i) (x i) σ P u A := by
  let P := barlow σ ∩ closedBall (0 : Point) 12
  obtain ⟨hP, h0⟩ : P.Finite ∧ (0 : Point) ∈ P :=
    ideal_window (observed_pairwise ha hs x) ⟨x, hx⟩ hY
  have hrep (z) (hz : z ∈ P) : ∃ p, tracksSite U X x p (A z) := by
    change A z ∈ observed U X x
    rw [hY]
    exact ⟨z, hz.1, rfl⟩
  choose! f hf using hrep
  have hcov := observed_coverage ha hs (P := P) (f := f) (x := x) (r := 12) (by
    rw [hY]
    rintro _ ⟨z, hz, rfl⟩ h
    have hzp : z ∈ P := ⟨hz, by simpa using h⟩
    exact ⟨z, hzp, hf z hzp⟩)
  have hclose : ∀ᶠ i in (U : Filter ℕ), ∀ z ∈ P,
      f z i ∈ (X i : Set Point) ∩ closedBall (x i) 13 ∧ dist (f z i) (x i + A z) ≤ ε :=
    (eventually_all_finite hP).mpr fun z hz =>
      observed_closeness he (by
        rw [A.norm_map]
        exact lt_of_le_of_lt (by simpa using hz.2 : ‖z‖ ≤ 12) (by norm_num)) (hf z hz)
  have hx0 := hf 0 h0
  rw [map_zero] at hx0
  filter_upwards [represented_eq ha hs hx0 hx, hcov,
    observed_injection hP A.injective.injOn (fun z hz => (hf z hz).2), hclose]
    with i hroot hc hi hd
  refine ⟨hP.toFinset, fun z => f z i, hσ, hroot, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hi
  · exact hP.coe_toFinset.symm.subset
  · rw [hP.coe_toFinset]
    exact Set.inter_subset_inter_right _ (closedBall_subset_closedBall (by norm_num))
  · rwa [hP.coe_toFinset]
  · rw [hP.coe_toFinset]
    rintro _ ⟨z, hz, rfl⟩
    exact (hd z hz).1
  · exact fun z hz => (hd z (hP.mem_toFinset.mp hz)).2

/-- Uniform matching from the unit kissing bound and rooted exact classification. -/
theorem rawPatchOfClassification
    (hk : ∀ S : Finset Point, (∀ x ∈ S, ‖x‖ = 1) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ dist x y) → S.card ≤ 12)
    (hclass : ∀ Y : Set Point, 0 ∈ Y → Y.Pairwise (fun a b => 1 ≤ dist a b) →
      (∀ y ∈ Y, (star Y y).ncard = 12) →
      ∃ (σ : ℤ → Fin 3) (A : OrthogonalMap), stacking σ ∧ Y = A '' barlow σ) :
    rawPatchClaim := by
  intro ε he
  by_contra! hn
  let L (i : ℕ) := (i : ℝ) + 17
  have hl (i : ℕ) : 16 < L i := by unfold L; linarith [(Nat.cast_nonneg (α := ℝ) i)]
  choose α hp hb X hs x hg hfail using fun i : ℕ =>
    hn (L i) (1 / ((i : ℝ) + 1)) (hl i) (by positivity)
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have ha : Tendsto α (U : Filter ℕ) (𝓝 0) :=
    (squeeze_zero (fun i => (hp i).le) (fun i => (hb i).le)
      tendsto_one_div_add_atTop_nhds_zero_nat).mono_left hu
  have hL : Tendsto L (U : Filter ℕ) atTop :=
    (tendsto_atTop_add_const_right _ (17 : ℝ) tendsto_natCast_atTop_atTop).mono_left hu
  have hs := Eventually.of_forall (f := (U : Filter ℕ)) hs
  have hg := Eventually.of_forall (f := (U : Filter ℕ)) hg
  have hY := observed_pairwise ha hs x
  have hx : tracksSite U X x x 0 := by
    refine ⟨hg.mono fun _ hi => (Finset.mem_filter.mp hi).1, ?_⟩
    simpa only [sub_self] using
      (tendsto_const_nhds (f := (U : Filter ℕ)) (x := (0 : Point)))
  obtain ⟨σ, A, hσ, heq⟩ := hclass (observed U X x) ⟨x, hx⟩ hY
    (fun y hy => star_card hk y (hY.mono fun _ hw => hw.1) (star_lower ha hL hs hg hy))
  obtain ⟨i, P, u, hi⟩ := (observed_patch he ha hs hx hσ heq).exists
  exact hfail i σ P u A hi

end Fcc
