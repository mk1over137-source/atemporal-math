/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import CameraTriple
import CameraProjected

/-! # A single regular projection for all Hamiltonian tours -/
open PlaneNull
namespace TourObservable
noncomputable section

variable {n : ℕ} {x : Fin n → Point}

private theorem separate_of_all (hp : Projected x)
    (h : ∀ z : Fin 6 ↪ Fin n,
      tripleTest (x (z 0)) (x (z 1)) (x (z 2)) (x (z 3)) (x (z 4)) (x (z 5)) ≠ 0) :
    Separate x := by
  intro i j k l p q ht he
  let z : Fin 6 ↪ Fin n := ⟨[i,j,k,l,p,q].get,List.nodup_iff_injective_get.mp ht⟩
  apply h z
  change tripleTest (x i) (x j) (x k) (x l) (x p) (x q) = 0
  simp at ht
  apply cut_collision _ _ _ _ _ he
  · exact hp.distinct.ne (by grind)
  · exact hp.distinct.ne (by grind)
  · exact hp.distinct.ne (by grind)
  · apply slope_ne hp <;> grind
  · apply slope_ne hp <;> grind

theorem viewable_depth (hg : GeneralPosition x) (hz : Function.Injective fun i => x i 2) :
    Viewable x := by
  let S := fun z : Fin 6 ↪ Fin n => goodTriple x (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)
  have ho (z) : IsOpen (S z) := triple_open
  have hd (z) : Dense (S z) := by
    apply triple_dense hg hz
    exact List.Nodup.map z.injective (show ([0,1,2,3,4,5] : List (Fin 6)).Nodup by decide)
  have hu := dense_iInter_of_isOpen ho hd
  obtain ⟨t,hp,ht⟩ := ((projected_dense hg hz).inter_of_isOpen_left hu (projected_open x)).nonempty
  exact ⟨t,hp,separate_of_all hp (Set.mem_iInter.mp ht)⟩

/-- A preliminary shear followed by a selected regular view suffices
for every configuration in general position. -/
theorem clear_exists (hg : GeneralPosition x) :
    ∃ a b t, Regular (view t (depth a b ∘ x)) := by
  obtain ⟨a,b,hz⟩ := separate_depth hg
  have hg' := depth_general hg a b
  have h := viewable_depth hg' hz
  exact ⟨a,b,camera (depth a b ∘ x),view_generalPosition hg' _,(camera_clear h).1,(camera_clear h).2⟩

end
end TourObservable
