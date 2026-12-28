module

public import FccRetained

/-!
P33. Edges outside the deep region are incident to a small set of sites.
Only centres in a slightly wider layer can send mass to these edges.
Bound the absolute mass before summing over the possible receiving edges.
-/

public section

namespace Fcc

/-- Each source edge contributes to one image, even for a noninjective map.
Restriction to an arbitrary set of target edges cannot increase absolute mass. -/
theorem emitted_abs_le (E : Point → Finset Edge) (c : Point → Edge → ℝ)
    (u : Point → Point) (v : Point) (F : Finset Edge) :
    (∑ e ∈ F, |emitted E c u v e|) ≤ ∑ f ∈ E v, |c v f| := by
  unfold emitted
  refine (Finset.sum_le_sum fun e _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun f _ => ?_
  simp only [apply_ite abs, abs_zero, Finset.sum_ite_eq]
  split
  · exact le_rfl
  · exact abs_nonneg _

/-- Every endpoint of an edge in the support lies within three bond lengths of zero. -/
theorem nearSegment_norm {v : Point} {e : Edge} (hr : 1 ≤ ‖v‖) (he : nearSegment v e)
    {z : Point} (hz : z ∈ e) : ‖z‖ ≤ 3 * ‖v‖ := by
  obtain ⟨t, ht, hd⟩ := he z hz
  have h := dist_triangle z (t • v) 0
  rw [dist_zero_right, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at h
  have hs : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  linarith [mul_le_of_le_one_left (norm_nonneg v) ht.2]

/-- Image endpoints of supported edges have distance at most six bond lengths
from the chart centre, for the indicated relative distortion. -/
theorem nearSegment_image {α T B : ℝ} {X : Finset Point} {x v : Point}
    {u : Point → Point} {e : Edge} {y : Point} (h : chart α T B X x u)
    (hb : B * α ≤ 1) (hr : 1 ≤ ‖v‖) (hv : 3 * ‖v‖ < T) (he : nearSegment v e)
    (hy : y ∈ Sym2.map u e) : dist x y ≤ 6 * ‖v‖ := by
  obtain ⟨z, hz, rfl⟩ := Sym2.mem_map.mp hy
  have hn := nearSegment_norm hr he hz
  have hd := chartRadiusError h (hn.trans_lt hv)
  rw [dist_comm]
  linarith [(abs_le.mp hd).2, mul_le_of_le_one_left (norm_nonneg z) hb]

private noncomputable def boundarySites (X A : Finset Point) (r : ℝ) : Finset Point :=
  X.filter fun x => ∃ y ∈ A, dist x y ≤ 40006 * r

private theorem between_edge_and_site {A : Finset Point} {r : ℝ} {e : Edge}
    (he : ¬ deepEdge A r e) : ∃ y ∈ e, ∃ z ∈ A, dist y z < 40000 * r := by
  unfold deepEdge at he
  push Not at he
  exact he

private theorem boundary_edge_card {α r : ℝ} {X A : Finset Point} {F : Finset Edge}
    (hF : F ⊆ actualEdges α X) (hb : ∀ e ∈ F, ¬ deepEdge A r e)
    (hd : ∀ x ∈ boundarySites X A r, (contacts α X x).card ≤ 12) :
    F.card ≤ (boundarySites X A r).card * 12 := by
  let incident := fun x => (contacts α X x).image fun y => s(x, y)
  have hu : F ⊆ (boundarySites X A r).biUnion incident := by
    intro e he
    obtain ⟨⟨x, y⟩, h, rfl⟩ := Finset.mem_image.mp (hF he)
    obtain ⟨hxy, hl⟩ := Finset.mem_filter.mp h
    obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hxy
    obtain ⟨w, hw, b, hB, hl'⟩ := between_edge_and_site (hb _ he)
    have hn : ∃ b ∈ A, dist w b ≤ 40006 * r := ⟨b, hB, by linarith [dist_nonneg (x := w) (y := b)]⟩
    rcases Sym2.mem_iff.mp hw with hw | hw <;> subst w
    · exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hn⟩,
        Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hne.symm, hl⟩, rfl⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hn⟩,
        Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hne,
          by rw [dist_comm]; exact hl⟩, Sym2.eq_swap⟩⟩
  exact (Finset.card_le_card hu).trans (Finset.card_biUnion_le_card_mul _ _ _
    (fun x hx => Finset.card_image_le.trans (hd x hx)))

private theorem retained_boundary_site {α L B r : ℝ} {X : Finset Point}
    {x v : Point} {u : Point → Point} {e : Edge}
    (hu : chart α (40 * chartRadius α L X x) B X x u)
    (hb : B * α ≤ 1) (hv : retained α L X x v) (hr : ‖v‖ = r)
    (he : nearSegment v e) (hn : ¬ deepEdge (bad α L X) r (Sym2.map u e)) :
    ∃ z ∈ bad α L X, dist x z ≤ 40006 * r := by
  obtain ⟨y, hy, z, hz, ht⟩ := between_edge_and_site hn
  obtain ⟨_, h1, h2⟩ := hv
  have h := nearSegment_image hu hb h1.le (by linarith) he hy
  exact ⟨z, hz, by linarith [dist_triangle x y z]⟩

private theorem received_abs_le {α L M : ℝ} {X S Y : Finset Point} {F : Finset Edge}
    {E : Point → Finset Edge} {c : Point → Edge → ℝ} {u : Point → Point → Point}
    (hm : ∀ v ∈ S, (∑ f ∈ E v, |c v f|) ≤ M)
    (hs : ∀ x ∈ X, ∀ v ∈ S, retained α L X x v → ∀ f ∈ E v, Sym2.map (u x) f ∈ F → x ∈ Y) :
    (∑ e ∈ F, |received α L X E c u S e|) ≤ (Y.card : ℝ) * (S.card * M) := by
  classical
  let g := fun x v e => if retained α L X x v then emitted E c (u x) v e else 0
  have he (e) (he : e ∈ F) : received α L X E c u S e = ∑ x ∈ Y ∩ X, ∑ v ∈ S, g x v e := by
    symm
    refine Finset.sum_subset (Finset.inter_subset_right (s₁ := Y)) ?_
    intro x hx hx'
    refine Finset.sum_eq_zero fun v hv => ?_
    unfold g
    split
    · rename_i ht
      refine Finset.sum_eq_zero fun f hf => ite_eq_right ?_
      intro h
      exact hx' (Finset.mem_inter.mpr ⟨hs x hx v hv ht f hf (h.symm ▸ he), hx⟩)
    · rfl
  have hv (x v) (hv : v ∈ S) : ∑ e ∈ F, |g x v e| ≤ M := by
    by_cases ht : retained α L X x v
    · simpa only [g, ite_eq_left ht] using (emitted_abs_le E c (u x) v F).trans (hm v hv)
    · simp only [g, ite_eq_right ht, abs_zero, Finset.sum_const_zero]
      exact (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (hm v hv)
  have hx (x) : ∑ e ∈ F, |∑ v ∈ S, g x v e| ≤ S.card * M := by
    refine (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_comm]
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum (hv x)
  refine (Finset.sum_le_sum fun e h => (congrArg abs (he e h)).le.trans
    (Finset.abs_sum_le_sum_abs _ _)).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
    (fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans ?_
  simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum (fun x (_ : x ∈ Y) => hx x)

private theorem boundary_abs_le {A F : Finset Edge} {Y S : Finset Point} {r B : ℝ}
    {g : Edge → ℝ} (hr : 0 ≤ r)
    (hi : ∀ e ∈ A, e ∉ F → g e = S.card * r / 6)
    (hc : F.card ≤ Y.card * 12)
    (hm : (∑ e ∈ F, |g e|) ≤ Y.card * (S.card * (B * r))) :
    (∑ e ∈ A, |g e - S.card * r / 6|) ≤ Y.card * (B + 2) * S.card * r := by
  let t := S.card * r / 6
  have ht : 0 ≤ t := by unfold t; positivity
  have eq : (∑ e ∈ A ∩ F, |g e - t|) = ∑ e ∈ A, |g e - t| := by
    refine Finset.sum_subset Finset.inter_subset_left fun e he hen => ?_
    have h := hi e he (fun h => hen (Finset.mem_inter.mpr ⟨he, h⟩))
    rw [h, show (S.card : ℝ) * r / 6 = t by rfl, sub_self, abs_zero]
  rw [← eq]
  refine (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    (fun _ _ _ => abs_nonneg _)).trans ?_
  refine (Finset.sum_le_sum fun e _ => abs_sub (g e) t).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, abs_of_nonneg ht]
  have hc' : (F.card : ℝ) ≤ Y.card * 12 := by exact_mod_cast hc
  refine (add_le_add hm (mul_le_mul_of_nonneg_right hc' ht)).trans_eq ?_
  unfold t
  ring

private theorem boundary_shell {α L r B : ℝ} {X S : Finset Point}
    {E : Point → Finset Edge} {c : Point → Edge → ℝ} {u : Point → Point → Point}
    (hB : B * α ≤ 1)
    (hd : ∀ x ∈ boundarySites X (bad α L X) r, (contacts α X x).card ≤ 12)
    (hu : ∀ x ∈ X, 2 ≤ chartRadius α L X x → chart α (40 * chartRadius α L X x) B X x (u x))
    (hr : 0 ≤ r) (hS : ∀ v ∈ S, ‖v‖ = r ∧ (∀ e ∈ E v, nearSegment v e) ∧
      (∑ e ∈ E v, |c v e|) ≤ B * r)
    (hi : ∀ e ∈ actualEdges α X, deepEdge (bad α L X) r e →
      received α L X E c u S e = (S.card : ℝ) * r / 6) :
    (∑ e ∈ actualEdges α X, |received α L X E c u S e - S.card * r / 6|) ≤
      (boundarySites X (bad α L X) r).card * (B + 2) * S.card * r := by
  classical
  let F := (actualEdges α X).filter fun e => ¬ deepEdge (bad α L X) r e
  have hn (e) (he : e ∈ F) := (Finset.mem_filter.mp he).2
  refine boundary_abs_le (F := F) hr ?_ ?_ (received_abs_le ?_ ?_)
  · intro e he he'
    exact hi e he (by_contra fun h' => he' (Finset.mem_filter.mpr ⟨he, h'⟩))
  · exact boundary_edge_card (Finset.filter_subset _ _) hn hd
  · exact fun v hv => (hS v hv).2.2
  · intro x hx v hv ht f hf' hfe
    exact Finset.mem_filter.mpr ⟨hx, retained_boundary_site (hu x hx ht.1) hB ht (hS v hv).1
      ((hS v hv).2.1 f hf') (hn _ hfe)⟩

/-- P33. The deep-edge identity and P08 give the full shell discrepancy bound,
uniform over shells, retained sets, collars and choices of charts. -/
theorem boundaryOfInterior (hd : degreeClaim) (B : ℝ) (hB : 0 < B) :
    ∃ a D : ℝ, 0 < a ∧ 0 < D ∧
      ∀ (E : Point → Finset Edge) (c : Point → Edge → ℝ), family B E c →
      ∀ α L : ℝ, 0 < α → α < min a (1 / 10) → ∀ X : Finset Point, separated α X →
      ∀ u : Point → Point → Point,
        (∀ x ∈ X, 2 ≤ chartRadius α L X x →
          chart α (40 * chartRadius α L X x) B X x (u x)) →
        (∀ (r : ℝ) (S : Finset Point), 1 < r → (S : Set Point) = {v ∈ lattice | ‖v‖ = r} →
          ∀ e ∈ actualEdges α X, deepEdge (bad α L X) r e →
            received α L X E c u S e = (S.card : ℝ) * r / 6) →
        shellBalance α L D X E c u := by
  obtain ⟨b, hb, hdeg⟩ := hd
  obtain ⟨K, hK, hpack⟩ := sitesNearSet
  refine ⟨min b (1 / B), K * 40007 ^ 3 * (B + 2), by positivity, by positivity, ?_⟩
  intro E c hf α L hα hsmall X hsep u hu hi r S hr hS
  obtain ⟨⟨h1, h2⟩, h3⟩ := (by simpa only [lt_min_iff] using hsmall :
    (α < b ∧ α < 1 / B) ∧ α < 1 / 10)
  have hba : B * α ≤ 1 := by linarith [(lt_div_iff₀ hB).mp h2]
  have hd' (x) (hx : x ∈ X) := ((hdeg α hα (lt_min h1 h3) X hsep).1 x hx).1
  have hs (v) (hv : v ∈ S) : ‖v‖ = r ∧ (∀ e ∈ E v, nearSegment v e) ∧
      (∑ e ∈ E v, |c v e|) ≤ B * r := by
    obtain ⟨hl, he⟩ := hS.subset hv
    have h := hf v hl (by rwa [he])
    exact ⟨he, fun e hE => (h.1 e hE).2.1, by simpa only [he] using h.2.2.2.1⟩
  have hid := hi r S hr hS
  have hpos := zero_lt_one.trans hr
  refine ⟨hid, (boundary_shell hba (fun x hx => hd' x (Finset.mem_filter.mp hx).1)
    hu hpos.le hs hid).trans ?_⟩
  let A := bad α L X
  have hc := hpack X (spaced_of_separated h3 hsep) A (boundarySites X A r) (40006 * r)
    (by positivity) (Finset.filter_subset _ _) (fun _ hx => (Finset.mem_filter.mp hx).2)
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + 40006 * r)
    (by linarith : 1 + 40006 * r ≤ 40007 * r) 3
  have hc' := hc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hK.le)
    (Nat.cast_nonneg _))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ B + 2))
    (Nat.cast_nonneg S.card)) hpos.le).trans_eq ?_
  unfold A
  ring

end Fcc
