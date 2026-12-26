/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof.
-/
import AmbientCore

/-! # Composition, inversion and change of coordinates for ambient motions -/
namespace PetalAmbient
noncomputable section

variable {S T U : Set Space}

private theorem inverse_rule {e : Space ≃ₜ Space} {r : ℝ}
    (h : ∀ z, e (r • z) = r • e z) (z : Space) :
    e.symm (r • z) = r • e.symm z := by
  apply e.injective
  rw [h, e.apply_symm_apply, e.apply_symm_apply]

theorem Moves.symm (h : Moves S T) : Moves T S := by
  obtain ⟨H,rfl⟩ := h
  refine ⟨⟨fun t => (H.map t).symm, H.invCont, H.cont, ?_,
    fun t r hr => inverse_rule (H.hom t r hr)⟩, ?_⟩
  · intro z
    exact (H.map 0).symm_apply_eq.mpr (H.start z).symm
  · exact (H.map 1).toEquiv.symm_image_image S

/-- Compose the two levels at each time. -/
def Motion.follow (H G : Motion) : Motion := by
  refine ⟨fun t => (H.map t).trans (G.map t), ?_, ?_, ?_, ?_⟩
  · exact G.cont.comp (continuous_fst.prodMk H.cont)
  · exact H.invCont.comp (continuous_fst.prodMk G.invCont)
  · intro z
    exact (congrArg (G.map 0) (H.start z)).trans (G.start z)
  · intro t r hr z
    simp only [Homeomorph.trans_apply, H.hom t r hr, G.hom t r hr]

theorem Moves.trans (h : Moves S T) (g : Moves T U) : Moves S U := by
  obtain ⟨H,rfl⟩ := h
  obtain ⟨G,rfl⟩ := g
  exact ⟨H.follow G, (Set.image_image (G.map 1) (H.map 1) S).symm⟩

/-- Conjugating the whole path works for either orientation of the chart. -/
theorem Moves.pull (e : Space ≃ₜ Space)
    (he : ∀ (r : ℝ), 0 ≤ r → ∀ z, e (r • z) = r • e z)
    (h : Moves (e '' S) (e '' T)) : Moves S T := by
  obtain ⟨H,hH⟩ := h
  have hc := continuous_fst.prodMk (e.continuous.comp
    (continuous_snd : Continuous (Prod.snd : unitInterval × Space → Space)))
  refine ⟨⟨fun t => (e.trans (H.map t)).trans e.symm, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact e.symm.continuous.comp (H.cont.comp hc)
  · exact e.symm.continuous.comp (H.invCont.comp hc)
  · intro z
    simp only [Homeomorph.trans_apply,H.start,Homeomorph.symm_apply_apply]
  · intro t r hr z
    simp only [Homeomorph.trans_apply, he r hr, H.hom t r hr, inverse_rule (he r hr)]
  · change (fun z => e.symm (H.map 1 (e z))) '' S = T
    rw [← Set.image_image e.symm (fun z => H.map 1 (e z)) S,
      ← Set.image_image (H.map 1) e S, hH]
    exact e.toEquiv.symm_image_image T

theorem carrier_insert (a p : ℕ) (E : Set (ℕ × ℕ)) :
    carrier (insert (a,p) E) = edge a p ∪ carrier E := by
  ext z
  constructor
  · rintro ⟨i,j,h,hz⟩
    rcases Set.mem_insert_iff.mp h with eq|he
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact .inl hz
    · exact .inr ⟨i,j,he,hz⟩
  · rintro (hz|⟨i,j,h,hz⟩)
    · exact ⟨a,p,.inl rfl,hz⟩
    · exact ⟨i,j,.inr h,hz⟩

end
end PetalAmbient
