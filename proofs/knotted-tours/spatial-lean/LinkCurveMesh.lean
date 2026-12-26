/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LinkCurveSegment

/-! # A mesh that works simultaneously during an entire motion

For disjoint compact source sets and a compact parameter space, injectivity
at each parameter gives a common positive distance between the two images.
Uniform continuity controls every chord by the distance between its
source endpoints. This does not impose smoothness on intermediate images.
-/

open PlaneNull LinkParity

namespace LinkOriented

noncomputable section

/-- The union of the sides of an indexed polygonal chain. -/
def traceSet {ι : Type*} (a : ι → Side) : Set Point :=
  ⋃ i, (a i).image

theorem compact_traceSet {ι : Type*} [Finite ι] (a : ι → Side) :
    IsCompact (traceSet a) := by
  refine isCompact_iUnion fun i => ?_
  rw [Side.image,segment_eq_image_lineMap]
  apply isCompact_Icc.image
  change Continuous (fun t : ℝ => AffineMap.lineMap (a i).p (a i).q t)
  simp only [AffineMap.lineMap_apply_module]
  fun_prop

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
  {H : X → Point ↪ Point} {A B : Set Point}

/-- Continuity jointly in the parameter and the spatial point. -/
def Joint {Y : Type*} [TopologicalSpace Y] (G : Y → Point ↪ Point) : Prop :=
  Continuous (fun z : Y × Point => G z.1 z.2)

private theorem separation (hc : Joint H) (ha : IsCompact A) (hb : IsCompact B)
    (hd : Disjoint A B) :
    ∃ d : ℝ, 0 < d ∧ ∀ t, ∀ p ∈ A, ∀ q ∈ B, d ≤ dist (H t p) (H t q) := by
  let S : Set (X × Point × Point) := Set.univ ×ˢ A ×ˢ B
  let D (r : X × Point × Point) := dist (H r.1 r.2.1) (H r.1 r.2.2)
  have hS : IsCompact S := isCompact_univ.prod (ha.prod hb)
  have hD : Continuous D :=
    (hc.comp (continuous_fst.prodMk continuous_snd.fst)).dist
      (hc.comp (continuous_fst.prodMk continuous_snd.snd))
  by_cases hs : S.Nonempty
  · obtain ⟨⟨r,p,q⟩,hm,hl⟩ := hS.exists_isMinOn hs hD.continuousOn
    have hn : p ≠ q := fun eq => Set.disjoint_left.mp hd hm.2.1 (eq.symm ▸ hm.2.2)
    change ∀ y ∈ S, D (r,p,q) ≤ D y at hl
    refine ⟨D (r,p,q),dist_pos.mpr ((H r).injective.ne hn),?_⟩
    intro t x hx y hy
    exact hl (t,x,y) ⟨Set.mem_univ _,hx,hy⟩
  exact ⟨1,one_pos,fun t p hp q hq => (hs ⟨(t,p,q),Set.mem_univ _,hp,hq⟩).elim⟩

private theorem close_chord {f : Point ↪ Point} {d : ℝ} (e : Side)
    (h : dist (f e.p) (f e.q) < d) {z : Point} (hz : z ∈ (chord f e).image) :
    dist z (f e.p) < d :=
  lt_of_le_of_lt (segment_subset_closedBall_left (f e.p) (f e.q) hz) h

/-- A single subdivision threshold for both sets and all times. -/
theorem uniform_mesh (hc : Joint H) (ha : IsCompact A) (hb : IsCompact B)
    (hd : Disjoint A B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, ∀ u v : Side, u.On A → v.On B →
      dist u.p u.q < δ → dist v.p v.q < δ →
      Disjoint (chord (H t) u).image (chord (H t) v).image := by
  obtain ⟨d,hd',sep⟩ := separation hc ha hb hd
  have hu := (isCompact_univ.prod (ha.union hb)).uniformContinuousOn_of_continuous
    hc.continuousOn
  obtain ⟨δ,hδ,hc'⟩ := Metric.uniformContinuousOn_iff.mp hu (d/2) (by positivity)
  refine ⟨δ,hδ,fun t u v hu hv lu lv => Set.disjoint_left.mpr ?_⟩
  intro z hz hw
  have diff (e : Side) (he : e.On (A ∪ B)) (le : dist e.p e.q < δ) :
      dist (H t e.p) (H t e.q) < d/2 :=
    hc' (t,e.p) ⟨Set.mem_univ _,he.1⟩ (t,e.q) ⟨Set.mem_univ _,he.2⟩
      (by rwa [dist_prod_same_left])
  have h₁ := close_chord u (diff u ⟨.inl hu.1,.inl hu.2⟩ lu) hz
  have h₂ := close_chord v (diff v ⟨.inr hv.1,.inr hv.2⟩ lv) hw
  have h₃ := sep t _ hu.1 _ hv.1
  linarith [dist_triangle_left (H t u.p) (H t v.p) z]

end
end LinkOriented
