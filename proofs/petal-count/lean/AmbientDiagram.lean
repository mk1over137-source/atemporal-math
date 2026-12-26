/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof.
-/
import AmbientBend
import AmbientChord
import AmbientPetal

/-! # The ordinary star with ranked heights and vertical joins

Tip j has the rank PetalGrid.page j. The strand at height w(i)
starts at the preceding tip and ends at tip i. At tip i it is connected
vertically to the strand at height w(i+1).
-/
namespace PetalAmbient
open PetalGrid PetalArc PetalCyclic Finset
noncomputable section

variable {n : ℕ}

private theorem step (hn : n ≠ 0) (i : Fin (2*n+1)) : Next univ i (i+1) := by
  have hv : (i+1).val = if i.val+1 < 2*n+1 then i.val+1 else 0 := by
    rw [Fin.val_add_eq_ite,Fin.val_one',Nat.mod_eq_of_lt (by omega)]
    split_ifs <;> omega
  refine ⟨mem_univ _,mem_univ _,?_,fun z _ hz => ?_⟩
  · intro e
    have he := congrArg Fin.val e
    split at hv <;> omega
  · unfold turn at hz
    split at hv <;> omega

private theorem incoming (hn : n ≠ 0) (i : Fin (2*n+1)) : page (i-1) ≠ page i := by
  apply (page_injective n).ne
  simpa only [sub_add_cancel] using (step hn (i-1)).2.2.1

variable (w : Equiv.Perm (Fin (2*n+1)))

private def rays (i : Fin (2*n+1)) : Set Space :=
  edge (w i).val (page i) ∪ edge (w (i+1)).val (page i)

private def radii (i : Fin (2*n+1)) : Set Space :=
  spoke (w i).val (page i) ∪ spoke (w (i+1)).val (page i)

private def spokes (i : Fin (2*n+1)) : Set Space :=
  spoke (w i).val (page (i-1)) ∪ spoke (w i).val (page i)

/-- The vertical connectors at the tips. -/
def connectors : Set Space := ⋃ i, link (w i).val (w (i+1)).val (page i)

/-- The horizontal star strands. -/
def strands : Set Space := ⋃ i, chord (w i).val (page (i-1)) (page i)

/-- The cone over the diagram in the affine chart. -/
def diagram : Set Space := strands w ∪ connectors w

private theorem split_rays (hn : n ≠ 0) : carrier (petal w) = ⋃ i, rays w i := by
  ext z
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨_,_,⟨i,_,j,_,h,e⟩,hz⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    refine ⟨j,?_⟩
    rcases h with rfl|h
    · exact .inl hz
    have he := succ_unique h (step hn j)
    subst i
    exact .inr hz
  · rintro ⟨i,h|h⟩
    · exact ⟨_,_,⟨i,mem_univ _,i,mem_univ _,.inl rfl,rfl⟩,h⟩
    exact ⟨_,_,⟨i+1,mem_univ _,i,mem_univ _,.inr (step hn i),rfl⟩,h⟩

private theorem regroup : (⋃ i, radii w i) = ⋃ i, spokes w i := by
  ext z
  simp only [Set.mem_iUnion,radii,spokes,Set.mem_union]
  constructor
  · rintro ⟨i,h|h⟩
    · exact ⟨i,.inr h⟩
    · exact ⟨i+1,.inl (by simpa using h)⟩
  · rintro ⟨i,h|h⟩
    · exact ⟨i-1,.inr (by simpa using h)⟩
    · exact ⟨i,.inl h⟩

private theorem open_all (hn : n ≠ 0) :
    Moves (carrier (petal w)) ((⋃ i, spokes w i) ∪ connectors w) := by
  rw [split_rays w hn,← regroup,connectors,← Set.iUnion_union_distrib]
  suffices Moves ((⋃ i, rays w i) ∪ ∅)
      ((⋃ i, radii w i ∪ link (w i).val (w (i+1)).val (page i)) ∪ ∅) by simpa
  apply assemble
  intro i
  have hne := (ranks_injective w true).ne (step hn i).2.2.1
  obtain ⟨H,e,f⟩ := open_page (page i) (w i).val (w (i+1)).val hne
  refine ⟨H,e,Set.image_empty _,fun j h => ?_⟩
  have fix := f (page j) ((page_injective n).ne h)
  exact ⟨(fix.mono (closed_subset _ _ _)).image_eq_self,
    (fix.mono (opened_subset _ _ _)).image_eq_self⟩

private theorem straighten_all (hn : n ≠ 0) :
    Moves ((⋃ i, spokes w i) ∪ connectors w) (diagram w) := by
  unfold diagram strands
  apply assemble
  intro i
  let S := univ.image (page (n := n))
  have mem (j : Fin (2*n+1)) : page j ∈ S := mem_image_of_mem _ (mem_univ _)
  obtain ⟨H,e,f,g⟩ := straighten (w i).val _ _ (incoming hn i) S (mem _) (mem _)
  refine ⟨H,e,Set.EqOn.image_eq_self ?_,fun j hj => ?_⟩
  · intro x hx
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hx
    apply f _ (mem k)
    rcases hk with ⟨u,s,_,_,rfl⟩|⟨u,s,_,_,rfl⟩ <;> rfl
  have fix := g (w j).val ((ranks_injective w true).ne hj)
  constructor <;> apply Set.EqOn.image_eq_self <;> apply fix.mono
  · rintro _ (⟨_,_,hs,l,rfl⟩|⟨_,_,hs,l,rfl⟩) <;> exact ⟨hs.trans l,rfl⟩
  · rintro _ ⟨_,_,ha,hb,rfl⟩
    exact ⟨add_nonneg ha hb,rfl⟩

/-- The arc presentation and the straight star are ambient isotopic. -/
theorem to_diagram (hn : n ≠ 0) : Moves (carrier (petal w)) (diagram w) :=
  (open_all w hn).trans (straighten_all w hn)

end
end PetalAmbient
