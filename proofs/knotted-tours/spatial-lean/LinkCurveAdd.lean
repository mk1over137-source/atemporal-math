/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LinkCurveCut

/-! # Oriented segment partitions and additive evaluations -/

open PlaneNull LinkParity

namespace LinkOriented

noncomputable section

namespace Cuts

variable {e : Side} {L : List Side} {S : Set Point}

theorem endpoints (h : Cuts e L) (hon : ∀ u ∈ L, u.On S) : e.On S := by
  induction h with
  | single e => exact hon e (List.mem_singleton_self _)
  | split _ _ _ hl hr =>
    exact ⟨(hl (fun _ h => hon _ (List.mem_append_left _ h))).1,
      (hr (fun _ h => hon _ (List.mem_append_right _ h))).2⟩

/-- A weight additive on single interior cuts adds over the entire partition. -/
theorem sum (h : Cuts e L) (hon : ∀ u ∈ L, u.On S) (P : Side → ℤ)
    (hp : ∀ (u : Side), u.image ⊆ e.image → u.On S → ∀ m ∈ S, ∀ h : Sbtw ℝ u.p m u.q,
      P u = P ⟨u.p,m,h.left_ne⟩ + P ⟨m,u.q,h.ne_right⟩) :
    P e = ∑ i, P (L.get i) := by
  have eq : ∑ i, P (L.get i) = (L.map P).sum := by
    simpa only [← List.map_ofFn,List.ofFn_get,Function.comp_apply] using
      (List.sum_ofFn (f := P ∘ L.get)).symm
  rw [eq]
  clear eq
  induction h with
  | single e => simp
  | @split e m L R h hl hr il ir =>
    have hl' := fun u hu => hon u (List.mem_append_left R hu)
    have hr' := fun u hu => hon u (List.mem_append_right L hu)
    have hv := hl.endpoints hl'
    have hw := hr.endpoints hr'
    have cv := convex_segment (𝕜 := ℝ) e.p e.q
    have h₁ := cv.segment_subset (left_mem_segment ℝ _ _) h.wbtw.mem_segment
    have h₂ := cv.segment_subset h.wbtw.mem_segment (right_mem_segment ℝ _ _)
    rw [hp e Set.Subset.rfl ⟨hv.1,hw.2⟩ _ hv.2 h,List.map_append,List.sum_append]
    exact congrArg₂ (· + ·) (il hl' (fun u hu => hp u (hu.trans h₁)))
      (ir hr' (fun u hu => hp u (hu.trans h₂)))

theorem weights {F : Frame} {w : Side} (h : Cuts e L)
    (hon : ∀ u ∈ L, u.On S) (hF : F.Good S) (hw : w.On S) (hd : Disjoint e.image w.image) :
    weight F e w = ∑ i, weight F (L.get i) w ∧
      weight F w e = ∑ i, weight F w (L.get i) := by
  have split (u : Side) (hu : u.image ⊆ e.image) (hs : u.On S) (m : Point) (hm : m ∈ S)
      (h : Sbtw ℝ u.p m u.q) :=
    subdivide (u := ⟨u.p,m,h.left_ne⟩) (v := ⟨m,u.q,h.ne_right⟩)
      hF hs hw hm rfl rfl rfl
      (mem_openSegment_of_ne_left_right h.left_ne h.right_ne h.wbtw.mem_segment)
      (hd.mono_left hu)
  exact ⟨h.sum hon (fun u => weight F u w) (fun u hu hs m hm h => (split u hu hs m hm h).1),
    h.sum hon (weight F w) (fun u hu hs m hm h => (split u hu hs m hm h).2)⟩

end Cuts

/-- Flatten an indexed family of partitions. -/
def pieces {ι : Type*} (R : ι → List Side) (i : Σ k, Fin (R k).length) : Side :=
  (R i.1).get i.2

variable {ι : Type*} {a : ι → Side} {R : ι → List Side}

theorem pieces_subset (hs : ∀ i, Cuts (a i) (R i)) (i : Σ k, Fin (R k).length) :
    (pieces R i).image ⊆ (a i.1).image :=
  (hs i.1).subset ((R i.1).get_mem i.2)

theorem trace_pieces (hs : ∀ i, Cuts (a i) (R i)) :
    traceSet (pieces R) = traceSet a := by
  ext p
  constructor
  · intro hp
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
    exact Set.mem_iUnion.mpr ⟨i.1,pieces_subset hs i hi⟩
  intro hp
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
  obtain ⟨u,hu,hp⟩ := ((hs i).cover p).mp hi
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hu
  exact Set.mem_iUnion.mpr ⟨⟨i,j⟩,hp⟩

theorem cycle_pieces [Fintype ι] (ha : Cycle (chain a (fun _ => 1)))
    (hs : ∀ i, Cuts (a i) (R i)) : Cycle (chain (pieces R) (fun _ => 1)) := by
  intro P
  refine Eq.trans ?_ (ha P)
  simp only [chain_apply,one_mul,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => Eq.symm ?_
  exact (hs i).sum (S := Set.univ) (fun _ _ => ⟨Set.mem_univ _,Set.mem_univ _⟩)
    (fun u => P u.p - P u.q) (fun _ _ _ _ _ _ => by dsimp; abel)

end
end LinkOriented
