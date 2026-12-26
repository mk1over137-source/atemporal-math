/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LinkCurveCover

/-! # Subdivision at the preimages of finitely many corners -/

open PlaneNull LinkParity

namespace LinkOriented

noncomputable section

/-- An oriented segment partition by strict interior cuts. -/
inductive Cuts : Side → List Side → Prop where
  | single (e : Side) : Cuts e [e]
  | split {e : Side} {m : Point} {L R : List Side}
    (h : Sbtw ℝ e.p m e.q) (hl : Cuts ⟨e.p,m,h.left_ne⟩ L)
    (hr : Cuts ⟨m,e.q,h.ne_right⟩ R) : Cuts e (L ++ R)

namespace Cuts

variable {e : Side} {L : List Side} {m : Point}

private theorem split_image (h : Sbtw ℝ e.p m e.q) :
    e.image = segment ℝ e.p m ∪ segment ℝ m e.q := by
  have hm := h.wbtw.mem_segment
  have cv := convex_segment (𝕜 := ℝ) e.p e.q
  refine Set.Subset.antisymm ?_ (Set.union_subset
    (cv.segment_subset (left_mem_segment ℝ _ _) hm)
    (cv.segment_subset hm (right_mem_segment ℝ _ _)))
  have hs := openSegment_subset_union e.p e.q
    (Set.image_subset_range _ _ h.mem_image_Ioo)
  rw [Side.image,← insert_endpoints_openSegment]
  rintro x (rfl|rfl|hx)
  · exact .inl (left_mem_segment ℝ _ _)
  · exact .inr (right_mem_segment ℝ _ _)
  rcases hs hx with rfl|h'|h'
  · exact .inl (right_mem_segment ℝ _ _)
  · exact .inl (openSegment_subset_segment ℝ _ _ h')
  exact .inr (openSegment_subset_segment ℝ _ _ h')

theorem cover (h : Cuts e L) (p : Point) :
    p ∈ e.image ↔ ∃ u ∈ L, p ∈ u.image := by
  induction h with
  | single e => simp
  | @split e m L R h _ _ hl hr =>
    rw [split_image (e := e) h,Set.mem_union]
    change p ∈ (Side.mk e.p m h.left_ne).image ∨ p ∈ (Side.mk m e.q h.ne_right).image ↔ _
    rw [hl,hr]
    simp only [List.mem_append]
    grind

theorem subset (h : Cuts e L) {u : Side} (hu : u ∈ L) : u.image ⊆ e.image :=
  fun p hp => (h.cover p).mpr ⟨u,hu,hp⟩

theorem interior (h : Cuts e L) {u : Side} (hu : u ∈ L) (hi : Sbtw ℝ u.p m u.q) :
    Sbtw ℝ e.p m e.q := by
  induction h with
  | single e => rwa [← List.mem_singleton.mp hu]
  | split h _ _ il ir =>
    rcases List.mem_append.mp hu with hl|hr
    · exact h.trans_left (il hl)
    exact h.trans_right (ir hr)

private theorem avoids (e : Side) (S : Finset Point) :
    ∃ L, Cuts e L ∧ ∀ u ∈ L, ∀ p ∈ S, ¬ Sbtw ℝ u.p p u.q := by
  classical
  induction S using Finset.strongInductionOn generalizing e
  rename_i S ih
  by_cases hit : ∃ m ∈ S, Sbtw ℝ e.p m e.q
  · obtain ⟨m,hm,h⟩ := hit
    obtain ⟨L,hl,il⟩ := ih _ (Finset.erase_ssubset hm) ⟨e.p,m,h.left_ne⟩
    obtain ⟨R,hr,ir⟩ := ih _ (Finset.erase_ssubset hm) ⟨m,e.q,h.ne_right⟩
    refine ⟨L ++ R,.split h hl hr,?_⟩
    intro u hu p hp hs
    rcases List.mem_append.mp hu with hL|hR
    · by_cases hn : p = m
      · subst p
        exact (hl.interior hL hs).ne_right rfl
      exact il _ hL _ (Finset.mem_erase.mpr ⟨hn,hp⟩) hs
    by_cases hn : p = m
    · subst p
      exact (hr.interior hR hs).ne_left rfl
    exact ir _ hR _ (Finset.mem_erase.mpr ⟨hn,hp⟩) hs
  refine ⟨[e],.single e,?_⟩
  intro u hu p hp hs
  rw [List.mem_singleton.mp hu] at hs
  exact hit ⟨p,hp,hs⟩

private theorem strict_of_open (e : Side) (h : m ∈ openSegment ℝ e.p e.q) :
    Sbtw ℝ e.p m e.q := by
  refine ⟨mem_segment_iff_wbtw.mp (openSegment_subset_segment ℝ _ _ h),?_,?_⟩
  · rintro rfl
    exact e.ne (left_mem_openSegment_iff.mp h)
  rintro rfl
  exact e.ne (right_mem_openSegment_iff.mp h)

/-- The final image need only be covered by a polygon. No condition is
placed on where the initial corners go in the target polygon. -/
theorem exists_straight {κ : Type*} [Finite κ] {f : Point ↪ Point} {b : κ → Side}
    {C : Set Point} (hc : Continuous f) (hC : C.Finite) (hm : CoversMeetings b C)
    (h : Set.MapsTo f e.image (traceSet b)) :
    ∃ L, Cuts e L ∧ ∀ u ∈ L, Straight f u ∧ ∃ j, (chord f u).image ⊆ (b j).image := by
  have hs := hC.preimage f.injective.injOn
  obtain ⟨L,hl,ha⟩ := avoids e hs.toFinset
  refine ⟨L,hl,fun u hu => ?_⟩
  have sub : Set.MapsTo f u.image (traceSet b) := fun _ h' => h (hl.subset hu h')
  obtain ⟨j,hj⟩ := covered_side hc sub hm
    (fun p hp h' => ha u hu p (hs.mem_toFinset.mpr h') (strict_of_open _ hp))
  have st := straight_of_contained hc hj
  exact ⟨st,j,by rw [← st.image hc]; exact hj.image_subset⟩

end Cuts

end
end LinkOriented
