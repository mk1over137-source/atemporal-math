/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LinkCurveAmbient

/-! # A spatial arc in a polygon away from its vertices

A connected arc missing every intersection of different target
sides lies in one side. A continuous injective parametrization of
a subarc of that side covers exactly its chord.
-/

open PlaneNull LinkParity

namespace LinkOriented

noncomputable section

variable {f : Point ↪ Point} {e u : Side}

private theorem radial_unique (u : Side) : Set.InjOn (dist u.p) u.image := by
  rw [Side.image,segment_eq_image_lineMap]
  rintro _ ⟨t,ht,rfl⟩ _ ⟨v,hv,rfl⟩ eq
  simp only [dist_left_lineMap,Real.norm_eq_abs,abs_of_nonneg ht.1,abs_of_nonneg hv.1] at eq
  rw [mul_right_cancel₀ (dist_pos.mpr u.ne).ne' eq]

private theorem radial_between (hc : Continuous f) (h : Set.MapsTo f e.image u.image)
    {z : Point} (hz : z ∈ e.image) :
    dist u.p (f z) ∈ Set.uIcc (dist u.p (f e.p)) (dist u.p (f e.q)) := by
  let g (r : ℝ) := dist u.p (f (AffineMap.lineMap e.p e.q r))
  have cont : Continuous g := by
    unfold g
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  have inj : Set.InjOn g (Set.Icc 0 1) := by
    intro r hr t ht eq
    exact AffineMap.lineMap_injective ℝ e.ne (f.injective
      (radial_unique u (h (lineMap_mem_segment ℝ _ _ hr)) (h (lineMap_mem_segment ℝ _ _ ht)) eq))
  rw [Side.image,segment_eq_image_lineMap] at hz
  obtain ⟨t,ht,rfl⟩ := hz
  suffices g t ∈ Set.uIcc (g 0) (g 1) by simpa [g] using this
  rw [Set.mem_uIcc]
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' zero_le_one cont.continuousOn inj with h|h
  · exact .inl ⟨h.monotoneOn (Set.left_mem_Icc.mpr zero_le_one) ht ht.1,
      h.monotoneOn ht (Set.right_mem_Icc.mpr zero_le_one) ht.2⟩
  exact .inr ⟨h.antitoneOn ht (Set.right_mem_Icc.mpr zero_le_one) ht.2,
    h.antitoneOn (Set.left_mem_Icc.mpr zero_le_one) ht ht.1⟩

theorem straight_of_contained (hc : Continuous f) (h : Set.MapsTo f e.image u.image) :
    Straight f e := by
  intro z hz
  let v := chord f e
  have sub : v.image ⊆ u.image := (convex_segment (𝕜 := ℝ) u.p u.q).segment_subset
    (h (left_mem_segment ℝ _ _)) (h (right_mem_segment ℝ _ _))
  have cv := (convex_segment (𝕜 := ℝ) v.p v.q).isPreconnected
  have c : ContinuousOn (dist u.p) v.image := (continuous_const.dist continuous_id).continuousOn
  have hl := left_mem_segment ℝ v.p v.q
  have hr := right_mem_segment ℝ v.p v.q
  have r : dist u.p (f z) ∈ dist u.p '' v.image := by
    rcases Set.mem_uIcc.mp (radial_between hc h hz) with h'|h'
    · exact cv.intermediate_value hl hr c h'
    exact cv.intermediate_value hr hl c h'
  obtain ⟨w,hw,eq⟩ := r
  exact radial_unique u (sub hw) (h hz) eq ▸ hw

/-- A set meeting every overlap of distinct target sides. -/
def CoversMeetings {κ : Type*} (b : κ → Side) (C : Set Point) : Prop :=
  ∀ i j, i ≠ j → (b i).image ∩ (b j).image ⊆ C

private theorem side_closed (u : Side) : IsClosed u.image := by
  rw [Side.image,← closure_openSegment]
  exact isClosed_closure

variable {κ : Type*} [Finite κ] {b : κ → Side} {C : Set Point}

private theorem connected_cover {s : Set Point} (hs : IsPreconnected s) (hn : s.Nonempty)
    (sub : s ⊆ traceSet b) (hm : CoversMeetings b C) (hd : Disjoint s C) :
    ∃ i, s ⊆ (b i).image := by
  obtain ⟨p,hp⟩ := hn
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (sub hp)
  let T := ⋃ j : {j // i ≠ j}, (b j.val).image
  have hT : IsClosed T := isClosed_iUnion_of_finite fun _ => side_closed _
  have hclr : ∀ x ∈ s, x ∈ (b i).image → x ∉ T := by
    intro x hx h₁ h₂
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h₂
    exact Set.disjoint_left.mp hd hx (hm _ _ j.property ⟨h₁,hj⟩)
  have hcov : s ⊆ (b i).image ∪ T := by
    intro x hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (sub hx)
    by_cases h : i = j
    · exact .inl (h.symm ▸ hj)
    exact .inr (Set.mem_iUnion.mpr ⟨⟨j,h⟩,hj⟩)
  have he : s ∩ ((b i).image ∩ T) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun x h => hclr x h.1 h.2.1 h.2.2
  exact ⟨i,(isPreconnected_iff_subset_of_disjoint_closed.mp hs _ _ (side_closed _) hT
    hcov he).resolve_right (fun h => hclr p hp hi (h hp))⟩

theorem covered_side (hc : Continuous f) (sub : Set.MapsTo f e.image (traceSet b))
    (hm : CoversMeetings b C) (hd : ∀ p ∈ openSegment ℝ e.p e.q, f p ∉ C) :
    ∃ j, Set.MapsTo f e.image (b j).image := by
  have hp := (convex_openSegment (𝕜 := ℝ) e.p e.q).isPreconnected.image f hc.continuousOn
  have hn : (f '' openSegment ℝ e.p e.q).Nonempty :=
    ⟨_,Set.mem_image_of_mem _ (midpoint_mem_openSegment _ _)⟩
  have hs : f '' openSegment ℝ e.p e.q ⊆ traceSet b :=
    Set.image_subset_iff.mpr (fun _ h => sub (openSegment_subset_segment ℝ _ _ h))
  have hdis : Disjoint (f '' openSegment ℝ e.p e.q) C := by
    rw [Set.disjoint_left]
    rintro _ ⟨p,hp,rfl⟩
    exact hd p hp
  obtain ⟨j,hj⟩ := connected_cover hp hn hs hm hdis
  have h' : Set.MapsTo f (openSegment ℝ e.p e.q) (b j).image := Set.image_subset_iff.mp hj
  have hm' := h'.closure hc
  rw [closure_openSegment,(side_closed _).closure_eq] at hm'
  exact ⟨j,hm'⟩

end
end LinkOriented
