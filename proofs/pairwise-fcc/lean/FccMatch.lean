module

public import FccMatchRaw
public import FccEstimates
import FccType
import FccLayerShell
import FccCollar

/-!
P10 and P13. Two-sided coverage transfers the twelve contacts to every
inner star. The coarse estimate already distinguishes both the star type
and the middle cutoff. The P11 estimate gives the finer error in fixedPatch.
-/

public section

open Finset Metric

namespace Fcc

/-- A smaller matching tolerance gives all the same data at the larger one. -/
theorem rawPatch.mono {ε δ : ℝ} {X : Finset Point} {x : Point} {σ : ℤ → Fin 3}
    {P : Finset Point} {u : Point → Point} {A : OrthogonalMap}
    (h : rawPatch ε X x σ P u A) (hle : ε ≤ δ) : rawPatch δ X x σ P u A := by
  obtain ⟨hs, h0, hi, h₁, h₂, h₃, h₄, hm⟩ := h
  exact ⟨hs, h0, hi, h₁, h₂, h₃, h₄, fun z hz => (hm z hz).trans hle⟩

private theorem matchDist {x v w y z : Point} {A : OrthogonalMap}
    (hv : dist y (x + A v) ≤ 1 / 200) (hw : dist z (x + A w) ≤ 1 / 200) :
    |dist y z - dist v w| ≤ 1 / 100 := by
  have h := dist_triangle4 y (x + A v) (x + A w) z
  have h' := dist_triangle4 (x + A v) y z (x + A w)
  rw [dist_add_left, A.isometry.dist_eq, dist_comm (x + A w)] at h
  rw [dist_add_left, A.isometry.dist_eq, dist_comm (x + A v)] at h'
  rw [abs_le]
  constructor <;> linarith

private theorem matchRadius {x z y : Point} {A : OrthogonalMap}
    (hz : dist y (x + A z) ≤ 1 / 200) : |dist y x - ‖z‖| ≤ 1 / 200 := by
  have hd := abs_dist_sub_le y (x + A z) x
  rw [dist_eq_norm (x + A z), add_sub_cancel_left, A.norm_map] at hd
  exact hd.trans hz

private theorem matchStarInside {σ : ℤ → Fin 3} {P : Finset Point}
    (hP : barlow σ ∩ closedBall 0 12 ⊆ P) {z : Point} (hz : ‖z‖ ≤ 11) :
    star (barlow σ) z ⊆ P := by
  intro v hv
  refine hP ⟨hv.1, mem_closedBall.mpr ?_⟩
  have h := dist_triangle v z 0
  rw [hv.2, dist_zero_right z] at h
  linarith

/-- P10. Fullness at image sites identifies the star, even if the matching
tolerance is larger than the contact window. -/
theorem rawPatch.stars {α L : ℝ} {X : Finset Point} {x : Point} {σ : ℤ → Fin 3}
    {P : Finset Point} {u : Point → Point} {A : OrthogonalMap}
    (h : rawPatch (1 / 200) X x σ P u A) (ha : α < 1 / 10) (hL : 16 < L)
    (hx : x ∈ good α L X) (z : Point) (hz : z ∈ P) (hz' : ‖z‖ ≤ 9) :
    Set.BijOn u (star (barlow σ) z) (contacts α X (u z)) := by
  obtain ⟨hs, _, hi, hP, hB, hX, hY, hm⟩ := h
  have hnear : dist (u z) x ≤ 10 := by linarith [(abs_le.mp (matchRadius (hm z hz))).2]
  have hinj := hi.mono (matchStarInside hP (z := z) (by linarith))
  have hcard : 12 ≤ (contacts α X (u z)).card := by
    by_contra! hlt
    have hy : u z ∈ X := (hY ⟨z, hz, rfl⟩).1
    have hfar := (mem_filter.mp hx).2 (u z) (mem_filter.mpr ⟨hy, hlt⟩)
    rw [dist_comm] at hfar
    linarith
  have hsub : (contacts α X (u z) : Set Point) ⊆ u '' star (barlow σ) z := by
    intro y hy
    obtain ⟨hyX, hne, hd⟩ := mem_filter.mp hy
    have hyx : dist y x ≤ 12 := by
      linarith [dist_triangle y (u z) x, dist_comm y (u z)]
    obtain ⟨w, hw, rfl⟩ := hX ⟨hyX, mem_closedBall.mpr hyx⟩
    have hgap := barlowGap hs.2 (hB hw).1 (hB hz).1 (fun e => hne (congrArg u e))
    refine ⟨w, ⟨(hB hw).1, hgap.resolve_right ?_⟩, rfl⟩
    have herr := (abs_le.mp (matchDist (hm w hw) (hm z hz))).1
    have hsqrt : (7 : ℝ) / 5 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    rw [dist_comm (u z)] at hd
    linarith
  have he : (u '' star (barlow σ) z).ncard = 12 :=
    hinj.ncard_image.trans (barlowStarCard hs.2 (hB hz).1)
  rw [Set.eq_of_subset_of_ncard_le hsub (by rw [he, Set.ncard_coe_finset]; exact hcard)
    (Set.finite_of_ncard_ne_zero (by rw [he]; decide))]
  exact hinj.bijOn_image

private theorem matchCut {d r : ℝ} (hg : 1 < d →
    d ^ 2 = 2 ∨ d ^ 2 = 8 / 3 ∨ d ^ 2 = 3 ∨ 11 / 3 ≤ d ^ 2)
    (hr : |r - d| ≤ 1 / 200) : r ≤ Real.sqrt (7 / 2) ↔ d ≤ Real.sqrt (7 / 2) := by
  have hq : (1.87 : ℝ) ≤ Real.sqrt (7 / 2) := Real.le_sqrt_of_sq_le (by norm_num)
  have hq' : Real.sqrt (7 / 2) ≤ 1.88 := Real.sqrt_le_iff.mpr (by norm_num)
  obtain ⟨hl, hu⟩ := abs_le.mp hr
  rcases le_or_gt d 1.8 with hd | hd
  · exact iff_of_true (by linarith) (by linarith)
  · have hlarge : 1.9 < d := by
      rcases hg (by linarith) with h | h | h | h <;> nlinarith
    exact iff_of_false (by linarith) (by linarith)

private theorem matchOutside {σ : ℤ → Fin 3} {z x : Point} {u : Point → Point}
    {α : ℝ} {X : Finset Point} (hs : ∀ k, σ k ≠ σ (k + 1)) (hzero : 0 ∈ barlow σ)
    (hz : z ∈ barlow σ) (hx : u 0 = x) (hy : u z ∈ X)
    (hin : ∀ v ∈ star (barlow σ) 0, u v = u z → v = z)
    (hroot : u z = x → z = 0)
    (hb : Set.BijOn u (star (barlow σ) 0) (contacts α X x)) :
    1 < ‖z‖ ↔ 1 + α < dist (u z) x := by
  constructor
  · intro h
    by_contra! hle
    have hne : u z ≠ x := by
      intro he
      rw [hroot he, norm_zero] at h
      exact (not_lt_of_ge zero_le_one) h
    obtain ⟨v, hv, he⟩ := hb.surjOn (mem_filter.mpr ⟨hy, hne, (dist_comm x (u z)).trans_le hle⟩)
    have hun := hv.2
    rw [hin v hv he, dist_zero_right] at hun
    exact h.ne hun.symm
  · intro h
    have hne : z ≠ 0 := by
      intro he
      obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero
        (show (star (barlow σ) 0).ncard ≠ 0 by rw [barlowStarCard hs hzero]; decide)
      rw [he, hx, dist_self] at h
      exact h.not_ge (dist_nonneg.trans (mem_filter.mp (hb.mapsTo hv)).2.2)
    rcases barlowGap hs hz hzero hne with hun | hfar
    · have hc := (mem_filter.mp (hb.mapsTo ⟨hz, hun⟩)).2.2
      rw [dist_comm] at hc
      exact (h.not_ge hc).elim
    · rw [dist_zero_right] at hfar
      exact lt_of_lt_of_le ((Real.lt_sqrt zero_le_one).mpr (by norm_num)) hfar

private theorem matchRoot {σ : ℤ → Fin 3} (hs : σ 0 = 0) : (0 : Point) ∈ barlow σ := by
  refine ⟨0, 0, 0, ?_⟩
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [layerPoint, hs]

/-- The ideal gap about √(7/2) and the root star bijection preserve the middle range. -/
theorem rawPatch.middle {α : ℝ} {X : Finset Point} {x : Point} {σ : ℤ → Fin 3}
    {P : Finset Point} {u : Point → Point} {A : OrthogonalMap}
    (h : rawPatch (1 / 200) X x σ P u A)
    (hb : Set.BijOn u (star (barlow σ) 0) (contacts α X x)) :
    Set.BijOn u {z ∈ barlow σ | 1 < ‖z‖ ∧ ‖z‖ ≤ Real.sqrt (7 / 2)}
      {y ∈ (X : Set Point) | 1 + α < dist y x ∧ dist y x ≤ Real.sqrt (7 / 2)} := by
  obtain ⟨hs, hx, hi, hP, hB, hX, hY, hm⟩ := h
  have hzero := matchRoot hs.1
  have h₀ : (0 : Point) ∈ P := hP ⟨hzero, mem_closedBall_self (by norm_num)⟩
  have hq : Real.sqrt (7 / 2) ≤ 12 := Real.sqrt_le_iff.mpr (by norm_num)
  have hm₁ (z) (hz : z ∈ P) : 1 < ‖z‖ ↔ 1 + α < dist (u z) x :=
    matchOutside hs.2 hzero (hB hz).1 hx (hY ⟨z, hz, rfl⟩).1
      (fun _ hv => hi (matchStarInside hP (by simp) hv) hz)
      (fun he => hi hz h₀ (he.trans hx.symm)) hb
  have hm₂ (z) (hz : z ∈ P) : dist (u z) x ≤ Real.sqrt (7 / 2) ↔ ‖z‖ ≤ Real.sqrt (7 / 2) :=
    matchCut ((layerShellProof σ hs).2.2.2 z (hB hz).1) (matchRadius (hm z hz))
  have hsub : {z ∈ barlow σ | 1 < ‖z‖ ∧ ‖z‖ ≤ Real.sqrt (7 / 2)} ⊆ (P : Set Point) :=
    fun z hz => hP ⟨hz.1, mem_closedBall.mpr ((dist_zero_right z).trans_le (hz.2.2.trans hq))⟩
  refine ⟨?_, hi.mono hsub, ?_⟩
  · intro z hz
    have hzP := hsub hz
    exact ⟨(hY ⟨z, hzP, rfl⟩).1, (hm₁ z hzP).mp hz.2.1, (hm₂ z hzP).mpr hz.2.2⟩
  · rintro y ⟨hy, hnear, hfar⟩
    obtain ⟨z, hz, rfl⟩ := hX ⟨hy, mem_closedBall.mpr (hfar.trans hq)⟩
    exact ⟨z, ⟨(hB hz).1, (hm₁ z hz).mpr hnear, (hm₂ z hz).mp hfar⟩, rfl⟩

private theorem matchType {α : ℝ} {X : Finset Point} {x : Point} {σ : ℤ → Fin 3}
    {P : Finset Point} {u : Point → Point} {A : OrthogonalMap}
    (h : rawPatch (1 / 200) X x σ P u A)
    (hb : ∀ z ∈ P, ‖z‖ ≤ 9 → Set.BijOn u (star (barlow σ) z) (contacts α X (u z)))
    (k i j : ℤ) (hz : ‖layerPoint σ k i j‖ ≤ 9) :
    hexType α X (u (layerPoint σ k i j)) = layerH σ k := by
  obtain ⟨hs, _, _, hP, _, _, _, hm⟩ := h
  let z := layerPoint σ k i j
  have hzP : z ∈ P :=
    hP ⟨⟨k, i, j, rfl⟩, mem_closedBall.mpr ((dist_zero_right z).trans_le (by linarith))⟩
  have hsub := matchStarInside hP (z := z) (by linarith)
  refine hexTypeLayer (hs.2 k) (hb z hzP hz) ?_
  exact fun v hv w hw => matchDist (hm v (hsub hv)) (hm w (hsub hw))

/-- P13. The hexagonal count records exactly the additional bad sites inside good. -/
theorem badCard (α L : ℝ) (X : Finset Point) :
    ((bad α L X).card : ℝ) = (X \ good α L X).card + hexCount α L X := by
  let H := (good α L X).filter fun x => hexType α X x = 1
  have hh : hexCount α L X = (H.card : ℝ) := by
    unfold H hexCount
    rw [← sum_boole]
    refine sum_congr rfl fun x _ => ?_
    simp [hexType]
  have he : bad α L X = (X \ good α L X) ∪ H := by
    ext x
    simp only [bad, H, mem_filter, mem_union, mem_sdiff]
    have hx : x ∈ good α L X → x ∈ X := fun h => (mem_filter.mp h).1
    tauto
  have hd : Disjoint (X \ good α L X) H :=
    disjoint_left.mpr fun _ hx hx' => (mem_sdiff.mp hx).2 (mem_filter.mp hx').1
  rw [he, card_union_of_disjoint hd, Nat.cast_add, hh]

/-- P09–14. Coarse matching and its quantitative upgrade give every field of
the fixed-patch conclusion at an arbitrary prescribed tolerance. -/
theorem patchOfMatching (hd : degreeClaim) (hraw : rawPatchClaim) (hupgrade : upgradeClaim) :
    patchClaim := by
  intro ε hε
  obtain ⟨e, B, he, hB, hup⟩ := hupgrade
  let δ := min ε (min e (1 / 200))
  obtain ⟨L, a, hL, ha, hr⟩ := hraw δ (by unfold δ; positivity)
  obtain ⟨b, hb, hdeg⟩ := hd
  obtain ⟨K, _, hcount⟩ := sitesNearSet
  let C := max B (K * (1 + L) ^ 3)
  refine ⟨L, min a (min b (1 / 10)), C, hL, by positivity, hB.trans_le (le_max_left _ _), ?_⟩
  intro α hα hs X hX
  obtain ⟨ha', hb'⟩ := lt_min_iff.mp hs
  have hten := (lt_min_iff.mp hb').2
  refine ⟨?_, badCard α L X, ?_, (hdeg α hα hb' X hX).2⟩
  · intro x hx
    obtain ⟨σ, P, u, A, h⟩ := hr α hα ha' X hX x hx
    have ht : rawPatch (1 / 200) X x σ P u A :=
      h.mono ((min_le_right _ _).trans (min_le_right _ _))
    have hstar := ht.stars hten hL hx
    have he' : rawPatch e X x σ P u A := h.mono ((min_le_right _ _).trans (min_le_left _ _))
    obtain ⟨R, hR⟩ := hup α hα X x σ P u A hX he' hstar
    obtain ⟨hst, hx', hi, hP, hB', hY, hU, hm⟩ := h.mono (show δ ≤ ε from min_le_left _ _)
    have hzero : (0 : Point) ∈ P :=
      hP ⟨matchRoot hst.1, mem_closedBall_self (by norm_num)⟩
    have hroot := hstar 0 hzero (by simp)
    rw [hx'] at hroot
    refine ⟨σ, P, u, A, R, hst, layerShellProof σ hst, hx', hi, hP, hB', hY, hU, hm, hstar,
      ?_, fun k i j hz => matchType ht hstar k i j (by linarith), ht.middle hroot⟩
    exact fun z hz hl => (hR z hz hl).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hα.le)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right B (K * (1 + L) ^ 3))
      (Nat.cast_nonneg _))
    refine hcount X (spaced_of_separated hten hX) _ _ L (by linarith) sdiff_subset ?_
    intro x hx
    obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
    simp only [good, mem_filter, hx, true_and] at hn
    push Not at hn
    exact hn

end Fcc
