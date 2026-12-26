/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof.
-/
import AmbientShear

/-! # Expanding a corner with the other choice of apex -/

namespace PetalAmbient
noncomputable section

private def flip : Space ≃ₜ Space where
  toFun v := ((v.2.1,v.1.2),(v.1.1,v.2.2))
  invFun v := ((v.2.1,v.1.2),(v.1.1,v.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem flip_image : flip '' yz = xy ∧ flip '' xy = yz ∧ flip '' xz = xz := by
  refine ⟨?_,?_,?_⟩ <;> rw [flip.image_eq_preimage_symm] <;> ext v <;>
    constructor <;> rintro ⟨s,t,hs,ht,h⟩
  · rw [← flip.apply_symm_apply v,h]
    exact ⟨t,s,ht,hs,rfl⟩
  · rw [h]
    exact ⟨t,s,ht,hs,rfl⟩
  · rw [← flip.apply_symm_apply v,h]
    exact ⟨t,s,ht,hs,rfl⟩
  · rw [h]
    exact ⟨t,s,ht,hs,rfl⟩
  · rw [← flip.apply_symm_apply v,h]
    exact ⟨t,s,ht,hs,rfl⟩
  · rw [h]
    exact ⟨t,s,ht,hs,rfl⟩

/-- Reverse the roles of the apex and the first base endpoint. -/
theorem corner {R : Set Space}
    (free : ∀ v ∈ R, v.2.1 + v.1.1 ≤ 0 ∨ v.1.2 + v.1.1 ≤ 0) :
    Moves (yz ∪ R) ((xz ∪ xy) ∪ R) := by
  apply Moves.pull flip (fun _ _ _ => rfl)
  rw [Set.image_union,Set.image_union,Set.image_union,flip_image.1,
    flip_image.2.1,flip_image.2.2]
  apply expand
  rintro _ ⟨v,hv,rfl⟩
  exact free v hv

end
end PetalAmbient
