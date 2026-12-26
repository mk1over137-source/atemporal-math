/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LinkCurveSum

/-! # Invariance through curved intermediate images

Subdivide both polygons until the chords between the moving samples
are disjoint throughout. The polygonal motion theorem then applies to
the refined chains. Additivity is used only at the observation times.
-/

open PlaneNull LinkParity

namespace LinkOriented

noncomputable section

section

variable {X : Type*} [TopologicalSpace X] {H : X → Point ↪ Point}

theorem Joint.time (hc : Joint H) (s : X) : Continuous (H s) :=
  hc.comp (continuous_const.prodMk continuous_id)

theorem Joint.motion {ι : Type*} (hc : Joint H) (a : ι → Side) :
    Motion (fun r => chord (H r) ∘ a) :=
  fun _ => ⟨hc.comp (continuous_id.prodMk continuous_const),
    hc.comp (continuous_id.prodMk continuous_const)⟩

/-- Control on one source side for the two observation times. -/
private def fineAt (f g : Point ↪ Point) (A : Set Point) (d : ℝ) (e : Side) : Prop :=
  e.image ⊆ A ∧ Straight f e ∧ Straight g e ∧ dist e.p e.q < d

private theorem fine_half {s t : X} {A : Set Point} {d : ℝ} {k : ℕ} {e : Side}
    (hc : Joint H) (h : fineAt (H s) (H t) A (2^(k+1) * d) e) (i : Bool) :
    fineAt (H s) (H t) A (2^k * d) (half e i) := by
  refine ⟨(half_subset e i).trans h.1, h.2.1.half_image (hc.time s) i,
    h.2.2.1.half_image (hc.time t) i, ?_⟩
  rw [half_length]
  have ht := h.2.2.2
  rw [pow_succ] at ht
  linarith

private theorem fine_on {f g : Point ↪ Point} {A : Set Point} {d : ℝ} {e : Side}
    (h : fineAt f g A d e) : e.On A :=
  ⟨h.1 (left_mem_segment ℝ _ _),h.1 (right_mem_segment ℝ _ _)⟩

private theorem dyadic [SequentialSpace X] [PreconnectedSpace X] {A B : Set Point} {d : ℝ}
    (hc : Joint H) (hd : Disjoint A B)
    (hm : ∀ r, ∀ u v : Side, u.On A → v.On B → dist u.p u.q < d → dist v.p v.q < d →
      Disjoint (chord (H r) u).image (chord (H r) v).image)
    (s t : X) (k : ℕ) {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → Side} {b : κ → Side}
    (ha : Cycle (chain a (fun _ => 1))) (hb : Cycle (chain b (fun _ => 1)))
    (sa : ∀ i, fineAt (H s) (H t) A (2^k * d) (a i))
    (sb : ∀ j, fineAt (H s) (H t) B (2^k * d) (b j)) :
    linking (chord (H s) ∘ a) (chord (H s) ∘ b) (fun _ => 1) (fun _ => 1) =
      linking (chord (H t) ∘ a) (chord (H t) ∘ b) (fun _ => 1) (fun _ => 1) := by
  induction k generalizing ι κ with
  | zero =>
    simp only [pow_zero,one_mul] at sa sb
    have ht := linking_seq (hc.motion a) (hc.motion b)
      (fun r => cycle_chord (H r) ha) (fun r => cycle_chord (H r) hb)
      (fun r i j => hm r _ _ (fine_on (sa i)) (fine_on (sb j)) (sa i).2.2.2 (sb j).2.2.2)
    exact ((IsLocallyConstant.iff_continuous _).mpr ht.continuous).apply_eq_of_preconnectedSpace s t
  | succ n ih =>
    have dis (i : ι) (j : κ) := hd.mono (sa i).1 (sb j).1
    rw [linking_bisect (hc.time s) ha hb (fun i => (sa i).2.1) (fun j => (sb j).2.1) dis,
        linking_bisect (hc.time t) ha hb (fun i => (sa i).2.2.1) (fun j => (sb j).2.2.1) dis]
    exact ih (cycle_bisect ha) (cycle_bisect hb)
      (fun i => fine_half hc (sa i.1) i.2) (fun j => fine_half hc (sb j.1) j.2)

end

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [PreconnectedSpace X]
  {H : X → Point ↪ Point} {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → Side} {b : κ → Side}

/-- A jointly continuous family of injective maps preserves the integer
linking of disjoint polygonal cycles between any two times at which the
source sides have straight images. Intermediate images may be curved. -/
theorem curved_invariant (hc : Joint H) (s t : X)
    (ha : Cycle (chain a (fun _ => 1))) (hb : Cycle (chain b (fun _ => 1)))
    (hd : ∀ i j, Disjoint (a i).image (b j).image)
    (sa : ∀ i, Straight (H s) (a i)) (sb : ∀ j, Straight (H s) (b j))
    (ta : ∀ i, Straight (H t) (a i)) (tb : ∀ j, Straight (H t) (b j)) :
    linking (chord (H s) ∘ a) (chord (H s) ∘ b) (fun _ => 1) (fun _ => 1) =
      linking (chord (H t) ∘ a) (chord (H t) ∘ b) (fun _ => 1) (fun _ => 1) := by
  have dis : Disjoint (traceSet a) (traceSet b) :=
    Set.disjoint_iUnion_left.mpr fun i => Set.disjoint_iUnion_right.mpr (hd i)
  obtain ⟨d,h,hm⟩ := uniform_mesh hc (compact_traceSet a) (compact_traceSet b) dis
  obtain ⟨R,hr⟩ := Metric.isBounded_iff.mp
    ((compact_traceSet a).union (compact_traceSet b)).isBounded
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (R/d) (by norm_num : (1 : ℝ) < 2)
  have hR := (div_lt_iff₀ h).mp hk
  apply dyadic hc dis hm s t k ha hb
  · intro i
    have hi : (a i).image ⊆ traceSet a := Set.subset_iUnion (fun i => (a i).image) i
    exact ⟨hi,sa i,ta i,lt_of_le_of_lt (hr (.inl (hi (left_mem_segment ℝ _ _)))
      (.inl (hi (right_mem_segment ℝ _ _)))) hR⟩
  intro j
  have hj : (b j).image ⊆ traceSet b := Set.subset_iUnion (fun j => (b j).image) j
  exact ⟨hj,sb j,tb j,lt_of_le_of_lt (hr (.inr (hj (left_mem_segment ℝ _ _)))
    (.inr (hj (right_mem_segment ℝ _ _)))) hR⟩

section

private theorem id_link {g : Point ↪ Point} (h : ∀ p, g p = p) (u : Side) :
    chord g u = u := by
  cases u
  simp [chord,h]

/-- Signed linking in space is invariant under an ambient isotopy
taking the chosen source sides to straight segments at time one.
There is no requirement on the intermediate shapes. -/
theorem ambient_isotopy (M : unitInterval → Point ≃ₜ Point)
    (hc : Continuous (fun z : unitInterval × Point => M z.1 z.2))
    (h0 : ∀ p, M 0 p = p)
    (ha : Cycle (chain a (fun _ => 1))) (hb : Cycle (chain b (fun _ => 1)))
    (hd : ∀ i j, Disjoint (a i).image (b j).image)
    (ta : ∀ i, Set.MapsTo (M 1) (a i).image (segment ℝ (M 1 (a i).p) (M 1 (a i).q)))
    (tb : ∀ j, Set.MapsTo (M 1) (b j).image (segment ℝ (M 1 (b j).p) (M 1 (b j).q))) :
    linking a b (fun _ => 1) (fun _ => 1) =
      linking (chord (M 1).toEquiv.toEmbedding ∘ a) (chord (M 1).toEquiv.toEmbedding ∘ b)
        (fun _ => 1) (fun _ => 1) := by
  let L (s : unitInterval) := (M s).toEquiv.toEmbedding
  have eq : chord (L 0) = id := funext (id_link h0)
  have hinit (e : Side) : Straight (L 0) e := by
    intro p hp
    rw [show L 0 p = p from h0 p,eq]
    exact hp
  have h := curved_invariant (H := L) hc 0 1 ha hb hd (fun _ => hinit _) (fun _ => hinit _) ta tb
  rw [eq,Function.id_comp,Function.id_comp] at h
  exact h

end

end
end LinkOriented
