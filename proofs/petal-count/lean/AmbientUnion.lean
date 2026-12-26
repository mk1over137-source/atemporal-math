/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof.
-/
import AmbientMotion
import Mathlib.Data.Fintype.Basic

/-! # Assembling a finite family of local replacements -/

namespace PetalAmbient

/-- A motion on each piece may be composed if its endpoint leaves both
versions of every other piece unchanged, as well as a common fixed set. -/
theorem assemble {ι : Type*} [Fintype ι] (A B : ι → Set Space) (R : Set Space)
    (step : ∀ i, ∃ H : Motion, H.map 1 '' A i = B i ∧ H.map 1 '' R = R ∧
      ∀ j, j ≠ i → H.map 1 '' A j = A j ∧ H.map 1 '' B j = B j) :
    Moves ((⋃ i, A i) ∪ R) ((⋃ i, B i) ∪ R) := by
  classical
  have aux (s : Finset ι) : ∃ H : Motion, H.map 1 '' R = R ∧
      (∀ i ∈ s, H.map 1 '' A i = B i) ∧ (∀ i ∉ s, H.map 1 '' A i = A i) := by
    induction s using Finset.induction_on with
    | empty =>
      let H : Motion := ⟨fun _ => Homeomorph.refl _,continuous_snd,continuous_snd,
        fun _ => rfl,fun _ _ _ _ => rfl⟩
      exact ⟨H,Set.image_id _,by simp,fun _ _ => Set.image_id _⟩
    | @insert i s hi ih =>
      obtain ⟨G,gR,inS,outS⟩ := ih
      obtain ⟨H,h,hR,other⟩ := step i
      have image (X : Set Space) :
          (G.follow H).map 1 '' X = H.map 1 '' (G.map 1 '' X) :=
        (Set.image_image (H.map 1) (G.map 1) X).symm
      refine ⟨G.follow H,by rw [image,gR,hR],?_,?_⟩
      · intro j hj
        rw [image]
        by_cases he : j = i
        · subst j
          rwa [outS i hi]
        rw [inS j ((Finset.mem_insert.mp hj).resolve_left he)]
        exact (other _ he).2
      · intro j hj
        simp only [Finset.mem_insert, not_or] at hj
        rw [image,outS j hj.2]
        exact (other _ hj.1).1
  obtain ⟨H,hR,h,_⟩ := aux Finset.univ
  refine ⟨H,?_⟩
  rw [Set.image_union,hR, Set.image_iUnion]
  simp_rw [fun i => h i (Finset.mem_univ _)]

end PetalAmbient
