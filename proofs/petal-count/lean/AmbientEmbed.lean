/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof.
-/
import AmbientEmbedArc

/-! # Every ordinary petal star embeds a circle in the unit three-sphere

Normalize the affine section along positive rays. The condition that the first
coordinates sum to one makes this normalization injective on the section.
Transport the resulting embedding to the ordinary star along the endpoint
homeomorphism of the ambient motion. -/

namespace PetalAmbient
open Topology NormedSpace PetalGrid PetalCyclic Finset
noncomputable section

private theorem pos_weight {E : Set (ℕ × ℕ)} (x : Sphere) (hx : x ∈ onSphere (carrier E)) :
    0 < (axes x.val).1.1 + (axes x.val).2.1 := by
  have hn : axes x.val ≠ 0 := by
    apply (map_ne_zero_iff axes axes.injective).mpr
    exact norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp x.property).trans_ne one_ne_zero)
  obtain ⟨a,p,_,r,s,hr,hs,h⟩ := hx
  rw [h] at hn ⊢
  simp only [dir, Prod.smul_mk, smul_eq_mul, mul_one]
  by_contra! h'
  rw [show r = 0 by linarith, show s = 0 by linarith, zero_smul, zero_smul] at hn
  exact hn rfl

private theorem rescale_carrier {E : Set (ℕ × ℕ)} (r : ℝ) (hr : 0 ≤ r) :
    ∀ z ∈ carrier E, r • z ∈ carrier E := by
  rintro _ ⟨a, p, he, t, u, ht, hu, rfl⟩
  refine ⟨a, p, he, r*t, r*u, mul_nonneg hr ht, mul_nonneg hr hu, ?_⟩
  rw [Prod.smul_mk, smul_smul, smul_smul]

private theorem smul_weight (a : ℝ) (z : Space) :
    (a • z).1.1 + (a • z).2.1 = a * (z.1.1 + z.2.1) :=
  (mul_add a z.1.1 z.2.1).symm

private theorem radial_inj {z w : Space}
    (hz : z.1.1 + z.2.1 = 1) (hw : w.1.1 + w.2.1 = 1)
    (h : normalize (axes.symm z) = normalize (axes.symm w)) : z = w := by
  have hn : z ≠ 0 := by
    rintro rfl
    simp at hz
  have h' := congrArg axes h
  simp only [NormedSpace.normalize, map_smul, axes.apply_symm_apply] at h'
  have he := congrArg (fun y : Space => y.1.1 + y.2.1) h'
  simp only [smul_weight, hz, hw, mul_one] at he
  rw [← he] at h'
  exact (smul_right_inj (inv_ne_zero (norm_ne_zero_iff.mpr
    ((map_ne_zero_iff axes.symm axes.symm.injective).mpr hn)))).mp h'

/-- The spherical join is an embedded circle whenever the affine section is. -/
theorem section_to_sphere {E : Set (ℕ × ℕ)} {f : Circle → Space}
    (hf : IsEmbedding f) (he : Set.range f = sectionOne E) :
    ∃ g : Circle → Sphere, IsEmbedding g ∧ Set.range g = onSphere (carrier E) := by
  have hs (t : Circle) : f t ∈ sectionOne E := he ▸ Set.mem_range_self t
  have hn (t : Circle) : axes.symm (f t) ≠ 0 := by
    apply (map_ne_zero_iff axes.symm axes.symm.injective).mpr
    intro h
    have hh := (hs t).2
    rw [h] at hh
    simp at hh
  let g : Circle → Sphere := fun t =>
    ⟨normalize (axes.symm (f t)), mem_sphere_zero_iff_norm.mpr (norm_normalize (hn t))⟩
  have hc : Continuous g := by
    have hc := axes.symm.continuous.comp hf.continuous
    exact ((hc.norm.inv₀ fun t => norm_ne_zero_iff.mpr (hn t)).smul hc).subtype_mk _
  have hi : Function.Injective g := by
    intro x y h
    exact hf.injective (radial_inj (hs x).2 (hs y).2 (congrArg Subtype.val h))
  refine ⟨g, (hc.isClosedEmbedding hi).isEmbedding, ?_⟩
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    change axes (normalize (axes.symm (f t))) ∈ carrier E
    rw [NormedSpace.normalize, map_smul, axes.apply_symm_apply]
    exact rescale_carrier _ (inv_nonneg.mpr (norm_nonneg _)) _ (hs t).1
  · intro hx
    have hp := pos_weight x hx
    let a := (axes x.val).1.1 + (axes x.val).2.1
    have hz : a⁻¹ • axes x.val ∈ Set.range f := by
      rw [he]
      exact ⟨rescale_carrier _ (inv_nonneg.mpr hp.le) _ hx,
        (smul_weight _ _).trans (inv_mul_cancel₀ hp.ne')⟩
    obtain ⟨t,ht⟩ := hz
    refine ⟨t, Subtype.ext ?_⟩
    change normalize (axes.symm (f t)) = x.val
    rw [ht, map_smul, axes.symm_apply_apply, normalize_smul_of_pos (inv_pos.mpr hp)]
    exact normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp x.property)

/-- The join polygon uses its actual Euclidean spherical realization. -/
theorem polygon_embedding {m : ℕ} {r q : Fin (m+1) → ℕ}
    (hm : m ≠ 0) (hr : Function.Injective r) (hq : Function.Injective q) :
    ∃ g : Circle → Sphere, IsEmbedding g ∧
      Set.range g = onSphere (carrier (polygon r q univ)) := by
  obtain ⟨_, hf, he⟩ := polygon_section_embedding hm hr hq
  exact section_to_sphere hf he

private theorem along_motion {S T : Set Sphere} (h : AmbientIsotopic S T)
    (hs : ∃ f : Circle → Sphere, IsEmbedding f ∧ Set.range f = S) :
    ∃ g : Circle → Sphere, IsEmbedding g ∧ Set.range g = T := by
  obtain ⟨f, hf, rfl⟩ := hs
  obtain ⟨H, _, _, _, rfl⟩ := h
  exact ⟨H 1 ∘ f, (H 1).isEmbedding.comp hf, Set.range_comp _ _⟩

private theorem square_polygon :
    polygon (Fin.val : Fin 2 → ℕ) Fin.val univ = {(0,0),(0,1),(1,1),(1,0)} := by
  ext e
  constructor
  · rintro ⟨i,_,j,_,_,rfl⟩
    fin_cases i <;> fin_cases j <;> simp
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl|rfl|rfl|rfl)
    · exact ⟨0, mem_univ _, 0, mem_univ _, .inl rfl, rfl⟩
    · exact ⟨0, mem_univ _, 1, mem_univ _, .inr (by unfold PetalArc.Next turn; decide), rfl⟩
    · exact ⟨1, mem_univ _, 1, mem_univ _, .inl rfl, rfl⟩
    · exact ⟨1, mem_univ _, 0, mem_univ _, .inr (by unfold PetalArc.Next turn; decide), rfl⟩

/-- The reference unknot itself has a circle parametrization. -/
theorem greatCircle_embedding :
    ∃ g : Circle → Sphere, IsEmbedding g ∧ Set.range g = greatCircle := by
  apply along_motion (square 0 1 0 1 zero_ne_one zero_ne_one).toGreatCircle
  rw [← square_polygon]
  exact polygon_embedding one_ne_zero Fin.val_injective Fin.val_injective

/-- For every permutation, the straight star with vertical connectors is
the range of a topological embedding of the circle in the unit three-sphere. -/
theorem star_embedding {n : ℕ} (w : Equiv.Perm (Fin (2*n+1))) :
    ∃ g : Circle → Sphere, IsEmbedding g ∧ Set.range g = star w := by
  by_cases hn : n = 0
  · rw [star, ite_eq_left hn]
    exact greatCircle_embedding
  rw [spherical_diagram w hn]
  apply along_motion ((to_diagram w hn).onSphere (fun a h => rescale_carrier a h.le))
  exact polygon_embedding (by omega) (ranks_injective w true) (page_injective n)

end
end PetalAmbient
