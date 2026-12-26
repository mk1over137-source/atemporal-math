/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof.
-/
import AmbientFaces

/-! # Destabilization through a vacant arc on either circle -/
namespace PetalAmbient
open PetalCyclic

variable {a b p q : ℕ} {E : Set (ℕ × ℕ)}

private theorem binding (hab : a ≠ b) (hpq : p ≠ q)
    (clean : ∀ x y, (x,y) ∈ E → x ≠ a ∧ y ≠ q) (fresh : (b,p) ∉ E)
    (rev : Bool) (gap : ∀ x y, (x,y) ∈ E → ¬ (if rev then turn b x a else turn a x b)) :
    Moves (carrier (insert (a,p) (insert (a,q) (insert (b,q) E))))
      (carrier (insert (b,p) E)) := by
  obtain ⟨f,hf,ha,hb,out⟩ := pair_chart a b hab rev
  let c : IntervalChart a b := ⟨f,hf,ha,hb⟩
  obtain ⟨_,_,ax⟩ := ha
  obtain ⟨_,_,by'⟩ := hb
  have h₁ : ∀ i j, (i,j) ∈ E → (f (dir i)).1 ≤ 0 ∧ (j ≠ p ∨ (f (dir i)).2 ≤ 0) := by
    intro i j he
    by_cases hi : i = b
    · subst i
      exact ⟨by rw [by'],.inl (fun e => fresh (e ▸ he))⟩
    have u := out i (clean i j he).1 hi (gap i j he)
    exact ⟨u.1,.inr u.2⟩
  have h₂ : ∀ i j, (i,j) ∈ insert (a,p) E → j ≠ q ∧
      ((f (dir i)).1 ≤ 0 ∨ (f (dir i)).2 ≤ 0) := by
    intro i j he
    rcases Set.mem_insert_iff.mp he with h|h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact ⟨hpq, .inr (by rw [ax])⟩
    exact ⟨(clean i j h).2, .inl (h₁ i j h).1⟩
  have A := (across_apex c h₂).symm
  have B := (across_corner c h₁).symm
  rw [carrier_insert] at A
  simp only [carrier_insert]
  rw [Set.union_assoc, Set.union_left_comm (edge a p)] at B
  rw [Set.union_assoc,Set.union_left_comm (edge b q),Set.union_left_comm (edge a q)] at A
  exact A.trans B

private theorem swap_image (E : Set (ℕ × ℕ)) :
    Homeomorph.prodComm Plane Plane '' carrier E = carrier (Prod.swap '' E) := by
  ext z
  constructor
  · rintro ⟨_,⟨i,j,h,r,s,hr,hs,rfl⟩,rfl⟩
    exact ⟨j,i,⟨(i,j),h,rfl⟩,s,r,hs,hr,rfl⟩
  · rintro ⟨i,j,⟨⟨a,b⟩,he,h⟩,r,s,hr,hs,rfl⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨_,⟨a,b,he,s,r,hs,hr,rfl⟩,rfl⟩

/-- A gap in the page order exchanges the planes for the whole motion. -/
theorem collapse (hab : a ≠ b) (hpq : p ≠ q)
    (clean : ∀ x y, (x,y) ∈ E → x ≠ a ∧ y ≠ q) (fresh : (b,p) ∉ E)
    (gap : (∀ x y, (x,y) ∈ E → ¬ turn a x b) ∨
      (∀ x y, (x,y) ∈ E → ¬ turn b x a) ∨ (∀ x y, (x,y) ∈ E → ¬ turn p y q)) :
    Moves (carrier (insert (a,p) (insert (a,q) (insert (b,q) E))))
      (carrier (insert (b,p) E)) := by
  rcases gap with h|h|h
  · exact binding hab hpq clean fresh false h
  · exact binding hab hpq clean fresh true h
  apply Moves.pull (Homeomorph.prodComm Plane Plane) (fun _ _ _ => rfl)
  rw [swap_image,swap_image]
  simp only [Set.image_insert_eq, Prod.swap_prod_mk]
  rw [Set.insert_comm, Set.insert_comm (p,a), Set.insert_comm (q,a)]
  refine binding hpq.symm hab.symm ?_ ?_ true ?_
  · rintro i j ⟨⟨u,v⟩,hv,eq⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact (clean _ _ hv).symm
  · rintro ⟨⟨i,j⟩,he,eq⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact fresh he
  · rintro i j ⟨⟨u,v⟩,hv,eq⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact h _ _ hv

end PetalAmbient
