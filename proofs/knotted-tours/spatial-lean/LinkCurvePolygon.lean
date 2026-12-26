/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LinkCurveRefine

/-! # Ambient isotopy between polygonal images

The isotopy need not match any of the given vertices. Cut the source
at the preimages of the target corners and crossing points. The final
sides inherit their traversal from these cuts of the source. This keeps
track of orientations even when the target set alone does not.
-/

open PlaneNull LinkParity

namespace LinkOriented

noncomputable section

variable {ι κ ι' κ' : Type*} {f : Point ↪ Point}
  {a : ι → Side} {b : κ → Side} {c : ι' → Side} {d : κ' → Side}

/-- The cut source sides are each mapped onto their chord within one
target side and the chords collectively cover the entire target. -/
def Follows (f : Point ↪ Point) (a : ι → Side) (c : ι' → Side) (R : ι → List Side) : Prop :=
  (∀ i, Cuts (a i) (R i)) ∧
  (∀ k, Straight f (pieces R k)) ∧
  (∀ k, ∃ j, (chord f (pieces R k)).image ⊆ (c j).image) ∧
  traceSet (chord f ∘ pieces R) = traceSet c

/-- A partition exists even if the two drawings have different numbers
of segments and the final map does not respect the vertices. -/
theorem follows_of_image [Finite ι'] (hc : Continuous f)
    (hc' : Pairwise fun i j => ((c i).image ∩ (c j).image).Finite)
    (h : f '' traceSet a = traceSet c) :
    ∃ R, Follows f a c R := by
  let P := {p : ι' × ι' // p.1 ≠ p.2}
  let C := ⋃ p : P, (c p.val.1).image ∩ (c p.val.2).image
  have hC : C.Finite := Set.finite_iUnion fun p => hc' p.property
  have hm : CoversMeetings c C :=
    fun i j hn => Set.subset_iUnion (fun p : P => (c p.val.1).image ∩ (c p.val.2).image)
      ⟨(i,j),hn⟩
  have hs (i : ι) : Set.MapsTo f (a i).image (traceSet c) := by
    rw [← h]
    exact fun p hp => ⟨p,Set.mem_iUnion.mpr ⟨i,hp⟩,rfl⟩
  choose R hR hside using fun i => Cuts.exists_straight hc hC hm (hs i)
  have hst (k : Σ i, Fin (R i).length) : Straight f (pieces R k) :=
    (hside k.1 _ ((R k.1).get_mem k.2)).1
  refine ⟨R,hR,hst,fun k => (hside k.1 _ ((R k.1).get_mem k.2)).2,?_⟩
  rw [trace_chord hc hst,trace_pieces hR,h]

variable [Fintype ι] [Fintype κ]

/-- For any ambient isotopy between polygonal images there are oriented
partitions of the source yielding the same signed linking on the target.
The orientations are transported by the endpoint homeomorphism. -/
theorem ambient_polygons [Finite ι'] [Finite κ']
    (M : unitInterval → Point ≃ₜ Point)
    (hc : Continuous (fun z : unitInterval × Point => M z.1 z.2)) (h0 : ∀ p, M 0 p = p)
    (ha : Cycle (chain a (fun _ => 1))) (hb : Cycle (chain b (fun _ => 1)))
    (hd : ∀ i j, Disjoint (a i).image (b j).image)
    (hc' : Pairwise fun i j => ((c i).image ∩ (c j).image).Finite)
    (hd' : Pairwise fun i j => ((d i).image ∩ (d j).image).Finite)
    (hma : M 1 '' traceSet a = traceSet c) (hmb : M 1 '' traceSet b = traceSet d) :
    let f := (M 1).toEquiv.toEmbedding
    ∃ R T, Follows f a c R ∧ Follows f b d T ∧
      linking a b (fun _ => 1) (fun _ => 1) =
        linking (chord f ∘ pieces R) (chord f ∘ pieces T) (fun _ => 1) (fun _ => 1) := by
  let f := (M 1).toEquiv.toEmbedding
  have hf : Continuous f := (M 1).continuous
  obtain ⟨R,hR⟩ := follows_of_image (a := a) hf hc' hma
  obtain ⟨T,hT⟩ := follows_of_image (a := b) hf hd' hmb
  refine ⟨R,T,hR,hT,?_⟩
  rw [linking_pieces ha hb hd hR.1 hT.1]
  exact ambient_isotopy M hc h0 (cycle_pieces ha hR.1) (cycle_pieces hb hT.1)
    (disjoint_pieces hd hR.1 hT.1) hR.2.1 hT.2.1

end
end LinkOriented
