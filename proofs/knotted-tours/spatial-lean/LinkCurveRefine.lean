/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LinkCurveAdd

/-! # The signed count on an arbitrary finite subdivision -/

open PlaneNull LinkParity

namespace LinkOriented

noncomputable section

variable {ι κ : Type*} {a : ι → Side} {b : κ → Side}
  {R : ι → List Side} {T : κ → List Side}

theorem disjoint_pieces (hd : ∀ i j, Disjoint (a i).image (b j).image)
    (ha : ∀ i, Cuts (a i) (R i)) (hb : ∀ j, Cuts (b j) (T j))
    (i : Σ k, Fin (R k).length) (j : Σ k, Fin (T k).length) :
    Disjoint (pieces R i).image (pieces T j).image :=
  (hd i.1 j.1).mono (pieces_subset ha i) (pieces_subset hb j)

private theorem on_piece_left (R : ι → List Side) (T : κ → List Side)
    (i : ι) (u : Side) (hu : u ∈ R i) : u.On (ends (pieces R) (pieces T)) := by
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hu
  exact ⟨.inl (.inl ⟨⟨i,k⟩,rfl⟩),.inl (.inr ⟨⟨i,k⟩,rfl⟩)⟩

private theorem on_piece_right (R : ι → List Side) (T : κ → List Side)
    (j : κ) (v : Side) (hv : v ∈ T j) : v.On (ends (pieces R) (pieces T)) := by
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hv
  exact ⟨.inr (.inl ⟨⟨j,k⟩,rfl⟩),.inr (.inr ⟨⟨j,k⟩,rfl⟩)⟩

theorem ends_pieces (ha : ∀ i, Cuts (a i) (R i)) (hb : ∀ j, Cuts (b j) (T j)) :
    ends a b ⊆ ends (pieces R) (pieces T) := by
  rintro _ ((⟨i,rfl⟩|⟨i,rfl⟩)|(⟨j,rfl⟩|⟨j,rfl⟩))
  · exact ((ha i).endpoints (on_piece_left R T i)).1
  · exact ((ha i).endpoints (on_piece_left R T i)).2
  · exact ((hb j).endpoints (on_piece_right R T j)).1
  exact ((hb j).endpoints (on_piece_right R T j)).2

/-- The two subdivisions need not have related sizes or cut locations. -/
theorem linking_pieces [Fintype ι] [Fintype κ]
    (ca : Cycle (chain a (fun _ => 1))) (cb : Cycle (chain b (fun _ => 1)))
    (hd : ∀ i j, Disjoint (a i).image (b j).image)
    (ha : ∀ i, Cuts (a i) (R i)) (hb : ∀ j, Cuts (b j) (T j)) :
    linking a b (fun _ => 1) (fun _ => 1) =
      linking (pieces R) (pieces T) (fun _ => 1) (fun _ => 1) := by
  obtain ⟨F,hF⟩ := Frame.exists_good _ (finite_ends (pieces R) (pieces T))
  have h := ends_pieces ha hb
  have hF' : F.Good (ends a b) :=
    ⟨hF.1.mono h,fun p hp q hq hn r hr => hF.2 p (h hp) q (h hq) hn r (h hr)⟩
  rw [linking_eq ca cb hd hF',linking_eq (cycle_pieces ca ha) (cycle_pieces cb hb)
    (disjoint_pieces hd ha hb) hF]
  simp only [one_mul]
  trans ∑ i, ∑ j, weight F (a i) (pieces T j)
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_sigma]
    have hi := (ha i).endpoints (on_piece_left R T i)
    exact Finset.sum_congr rfl fun j _ =>
      ((hb j).weights (on_piece_right R T j) hF hi (hd i j).symm).2
  rw [Finset.sum_comm,Finset.sum_comm (f := fun i j => weight F (pieces R i) (pieces T j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_sigma]
  have hj := on_piece_right R T j.1 _ ((T j.1).get_mem j.2)
  exact Finset.sum_congr rfl fun i _ => ((ha i).weights (on_piece_left R T i) hF hj
    ((hd i j.1).mono_right (pieces_subset hb j))).1

theorem trace_chord {f : Point ↪ Point} (hc : Continuous f)
    (h : ∀ i, Straight f (a i)) : traceSet (chord f ∘ a) = f '' traceSet a := by
  simp only [traceSet,Set.image_iUnion,fun i => (h i).image hc,Function.comp_apply]

end
end LinkOriented
