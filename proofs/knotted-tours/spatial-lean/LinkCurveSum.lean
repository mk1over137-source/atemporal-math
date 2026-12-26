/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LinkCurveMesh

/-! # Additivity under simultaneous bisection of two polygonal chains

The cuts in the source are at midpoints. At the observation time they
can be at arbitrary interior points. A projection good for the refined
corners is also good for the original corners.
-/

open PlaneNull LinkParity

namespace LinkOriented

noncomputable section

variable {f : Point ↪ Point} {S : Set Point} {F : Frame} {u v : Side}

theorem Straight.disjoint (hu : Straight f u) (hv : Straight f v) (hc : Continuous f)
    (hd : Disjoint u.image v.image) :
    Disjoint (chord f u).image (chord f v).image := by
  rw [← hu.image hc,← hv.image hc]
  exact Set.disjoint_image_of_injective f.injective hd

private theorem whole_side (h : ∀ b, (chord f (half u b)).On S) :
    (chord f u).On S :=
  ⟨(h true).1,(h false).2⟩

private theorem pair_halves (hF : F.Good S) (hc : Continuous f)
    (hu : Straight f u) (hv : Straight f v)
    (su : ∀ b, (chord f (half u b)).On S) (sv : ∀ b, (chord f (half v b)).On S)
    (hd : Disjoint u.image v.image) :
    weight F (chord f u) (chord f v) =
      ∑ i, ∑ j, weight F (chord f (half u i)) (chord f (half v j)) := by
  have cuts {e : Side} (h : Straight f e) :
      (chord f (half e true)).q ∈ openSegment ℝ (chord f e).p (chord f e).q :=
    mem_openSegment_of_ne_left_right (chord f (half e true)).ne
      (chord f (half e false)).ne.symm (h (midpoint_mem_segment _ _))
  rw [Fintype.sum_bool]
  refine (subdivide (v := chord f (half u false)) hF (whole_side su) (whole_side sv)
    (su true).2 rfl rfl rfl (cuts hu) (hu.disjoint hv hc hd)).1.trans ?_
  have right (i : Bool) := (subdivide (v := chord f (half v false)) hF (whole_side sv)
    (su i) (sv true).2 rfl rfl rfl (cuts hv) (hv.disjoint (hu.half_image hc i) hc
      (hd.mono_left (half_subset u i)).symm)).2
  simp only [Fintype.sum_bool,right]

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → Side} {b : κ → Side}

/-- Bisect all sides once. -/
def bisect (a : ι → Side) (i : ι × Bool) : Side := half (a i.1) i.2

theorem cycle_bisect (ha : Cycle (chain a (fun _ => 1))) :
    Cycle (chain (bisect a) (fun _ => 1)) := by
  intro P
  rw [chain_apply,Fintype.sum_prod_type]
  refine Eq.trans ?_ (ha P)
  rw [chain_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fintype.sum_bool,bisect,half,one_mul]
  abel

theorem cycle_chord (f : Point ↪ Point) (ha : Cycle (chain a (fun _ => 1))) :
    Cycle (chain (chord f ∘ a) (fun _ => 1)) := by
  intro P
  simpa only [chain_apply,Function.comp_apply,chord] using ha (P ∘ f)

private theorem sum_bisect {g : ι × Bool → κ × Bool → ℤ} :
    ∑ i, ∑ j, g i j = ∑ i, ∑ j, ∑ u, ∑ v, g (i,u) (j,v) := by
  simp only [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Simultaneous bisection, before applying a map straight on each side,
preserves the signed count in the image. -/
theorem linking_bisect (hc : Continuous f)
    (ha : Cycle (chain a (fun _ => 1))) (hb : Cycle (chain b (fun _ => 1)))
    (sa : ∀ i, Straight f (a i)) (sb : ∀ j, Straight f (b j))
    (hd : ∀ i j, Disjoint (a i).image (b j).image) :
    linking (chord f ∘ a) (chord f ∘ b) (fun _ => 1) (fun _ => 1) =
      linking (chord f ∘ bisect a) (chord f ∘ bisect b) (fun _ => 1) (fun _ => 1) := by
  let T := ends (chord f ∘ bisect a) (chord f ∘ bisect b)
  obtain ⟨G,hG⟩ := Frame.exists_good T (finite_ends _ _)
  have hu (i : ι) (x : Bool) : (chord f (half (a i) x)).On T :=
    ⟨.inl (.inl ⟨(i,x),rfl⟩),.inl (.inr ⟨(i,x),rfl⟩)⟩
  have hv (j : κ) (y : Bool) : (chord f (half (b j) y)).On T :=
    ⟨.inr (.inl ⟨(j,y),rfl⟩),.inr (.inr ⟨(j,y),rfl⟩)⟩
  have sub : ends (chord f ∘ a) (chord f ∘ b) ⊆ T := by
    rintro _ ((⟨i,rfl⟩|⟨i,rfl⟩)|(⟨j,rfl⟩|⟨j,rfl⟩))
    · exact (hu i true).1
    · exact (hu i false).2
    · exact (hv j true).1
    exact (hv j false).2
  have hg : G.Good (ends (chord f ∘ a) (chord f ∘ b)) :=
    ⟨hG.1.mono sub,fun p hp q hq hn r hr => hG.2 p (sub hp) q (sub hq) hn r (sub hr)⟩
  have d' (i : ι × Bool) (j : κ × Bool) :
      Disjoint (chord f (bisect a i)).image (chord f (bisect b j)).image :=
    ((sa i.1).half_image hc i.2).disjoint ((sb j.1).half_image hc j.2) hc
      ((hd i.1 j.1).mono (half_subset _ _) (half_subset _ _))
  rw [linking_eq (cycle_chord f ha) (cycle_chord f hb)
    (fun i j => (sa i).disjoint (sb j) hc (hd i j)) hg,
    linking_eq (cycle_chord f (cycle_bisect ha)) (cycle_chord f (cycle_bisect hb)) d' hG]
  simp only [one_mul,Function.comp_apply]
  rw [sum_bisect]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact pair_halves hG hc (sa i) (sb j) (hu i) (hv j) (hd i j)

end
end LinkOriented
