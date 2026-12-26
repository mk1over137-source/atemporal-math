/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof.
-/
import AmbientRegularDrawing

/-! # Real-parameter petal stars on the three-sphere -/

namespace PetalAmbient.CyclicTips
open PetalArc PetalGrid PetalCyclic Finset Topology
noncomputable section

private theorem point_nat (i : ℕ) : point i = tip i := by
  simp [point,tip,weight,dir]

private theorem side_chord (i j h : ℕ) : side (node i h) (node j h) = chord h i j := by
  ext z
  simp only [side,chord,node,point_nat,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,mul_one,
    add_mul,Set.mem_ofPred_eq]

private theorem side_link (i h k : ℕ) : side (node i h) (node i k) = link h k i := by
  rw [full_link]
  ext z
  simp only [side,node,point_nat,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,mul_one,
    add_smul,Set.mem_ofPred_eq]

private theorem side_scale {A B : Space} {z : Space}
    (hz : z ∈ side A B) {r : ℝ} (hr : 0 ≤ r) : r • z ∈ side A B := by
  obtain ⟨s,t,hs,ht,rfl⟩ := hz
  exact ⟨r*s,r*t,mul_nonneg hr hs,mul_nonneg hr ht,
    by rw [smul_add,smul_smul,smul_smul]⟩

variable {n : ℕ} (w : Equiv.Perm (Fin (2*n+1)))

private theorem drawing_scale (p : Fin (2*n+1) → ℝ) (r : ℝ) (hr : 0 ≤ r) :
    ∀ z ∈ drawing w p, r • z ∈ drawing w p := by
  intro z hz
  rcases hz with h | h
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    exact .inl (Set.mem_iUnion.mpr ⟨i, side_scale hi hr⟩)
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    exact .inr (Set.mem_iUnion.mpr ⟨i, side_scale hi hr⟩)

/-- Integer labels recover the original coordinates exactly. -/
theorem integer_drawing :
    drawing w (fun i => (i.val : ℝ)) = diagram w := by
  simp only [drawing,diagram,strands,connectors,label,side_chord,side_link]

/-- Real-parameter star. The one-strand convention remains the great circle. -/
def orderedStar (p : Fin (2*n+1) → ℝ) : Set Sphere :=
  if n = 0 then greatCircle else onSphere (drawing w p)

private theorem strict_integers : StrictMono (fun i : Fin (2*n+1) => (i.val : ℝ)) := by
  intro i j hij
  exact Nat.cast_lt.mpr hij

variable {p : Fin (2*n+1) → ℝ}

/-- Moving the tips through any strict label system gives an ambient isotopy
of the entire star, independently of the permutation. -/
theorem ordered_isotopy (hp : StrictMono p) :
    AmbientIsotopic (star w) (orderedStar w p) := by
  by_cases hn : n = 0
  · rw [star,orderedStar,ite_eq_left hn,ite_eq_left hn]
    exact ⟨fun _ => Homeomorph.refl _, continuous_snd, continuous_snd,
      fun _ => rfl, Set.image_id _⟩
  rw [orderedStar,ite_eq_right hn,spherical_diagram w hn,← integer_drawing w]
  exact (move_drawing w strict_integers hp).onSphere (fun r h => drawing_scale w _ r h.le)

/-- Every permutation has an embedded realization with these tip positions. -/
theorem ordered_embedding (hp : StrictMono p) :
    ∃ f : Circle → Sphere, IsEmbedding f ∧ Set.range f = orderedStar w p := by
  obtain ⟨H,_,_,_,he⟩ := ordered_isotopy w hp
  obtain ⟨g,hg,hr⟩ := star_embedding w
  exact ⟨H 1 ∘ g, (H 1).isEmbedding.comp hg, by rw [Set.range_comp,hr,he]⟩

theorem ordered_certified (hp : StrictMono p) (hw : Certified w) :
    AmbientIsotopic (orderedStar w p) greatCircle := by
  by_cases hn : n = 0
  · simpa only [star,orderedStar,ite_eq_left hn] using star_certified w hw
  have h := reduce (ranks_injective w true) (page_injective n) (page_valid n) hw
    (by rw [card_univ,Fintype.card_fin]; omega)
  have hm := move_drawing w hp strict_integers
  rw [integer_drawing] at hm
  rw [orderedStar,ite_eq_right hn,← onSphere_standard]
  exact (hm.trans ((to_diagram w hn).symm.trans h)).onSphere
    (fun r h => drawing_scale w p r h.le)

/-- Cancellation implies the unknot for every strictly ordered placement. -/
theorem ordered_unknot (hp : StrictMono p) (hw : Cancellable w) :
    AmbientIsotopic (orderedStar w p) greatCircle :=
  ordered_certified w hp (certificate hw)

theorem ordered_probability (hp : StrictMono p) :
    (F (2*n+1) : ℝ) / (2*n+1).factorial ≤
      probability (2*n+1) (fun w => AmbientIsotopic (orderedStar w p) greatCircle) :=
  probability_lower _ _ (fun w => ordered_certified w hp)

end
end PetalAmbient.CyclicTips
