/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LinkProjection

/-! # A projection-independent mod-two linking table

Only the disjoint entries are needed for the matrix rank. Those entries
agree for every admissible projection of the three-shear form. -/

namespace LinkParity

open PlaneNull TriangleRank Finset

noncomputable section

variable {α : Type*} [DecidableEq α]

private def cycle (g : Finset α → List Side) (a b c : α) : List Side :=
  g {b,c} ++ (g {a,c} ++ g {a,b})

private theorem cycle_closed {g : Finset α → List Side} {v : α → Point}
    (hp : ∀ i j, i ≠ j → Route (g {i,j}) (v i) (v j)) {a b c : α} (h : [a,b,c].Nodup) :
    Closed (cycle g a b c) := by
  intro Q
  simp at h
  simp only [cycle,List.map_append,List.sum_append]
  rw [(hp b c (by grind)).boundary,(hp a c (by grind)).boundary,(hp a b (by grind)).boundary]
  grind

private theorem cycle_member {g : Finset α → List Side} {a b c : α} {e : Side}
    (hn : [a,b,c].Nodup) (h : e ∈ cycle g a b c) :
    ∃ i ∈ ({a,b,c} : Finset α), ∃ j ∈ ({a,b,c} : Finset α), i ≠ j ∧ e ∈ g {i,j} := by
  simp at hn
  simp only [cycle,List.mem_append] at h
  rcases h with h|h|h
  · exact ⟨b,by simp,c,by simp,by grind,h⟩
  · exact ⟨a,by simp,c,by simp,by grind,h⟩
  · exact ⟨a,by simp,b,by simp,by grind,h⟩

private theorem cycle_sum (g : Finset α → List Side) (F : Frame) {a b c d x y : α}
    (h : [a,b,c].Nodup) (k : [d,x,y].Nodup) :
    spatialLink F g {a,b,c} {d,x,y} =
    crossings ((cycle g a b c).map F.render) ((cycle g d x y).map F.render) := by
  unfold spatialLink
  rw [expand _ h k]
  simp only [row, crossings, cycle, List.map_append, List.sum_append, List.sum_map_add]

private theorem cycle_on {g : Finset α → List Side} {S : Set Point} {a b c : α}
    (he : ∀ T, ∀ e ∈ g T, e.On S) (e : Side) (h : e ∈ cycle g a b c) : e.On S := by
  simp only [cycle,List.mem_append] at h
  rcases h with h|h|h <;> exact he _ _ h

/-- For disjoint triangles, any two good frames on a common finite set of
corners give equal mod-two linking numbers. -/
theorem spatialLink_independent {v : α → Point} {g : Finset α → List Side}
    (hp : ∀ i j, i ≠ j → Route (g {i,j}) (v i) (v j))
    (hd : ∀ i j k l, [i,j,k,l].Nodup → ∀ e ∈ g {i,j}, ∀ f ∈ g {k,l},
      Disjoint e.image f.image)
    {S : Set Point} (hs : S.Finite) (he : ∀ T, ∀ e ∈ g T, e.On S)
    {F G : Frame} (hF : F.Good S) (hG : G.Good S)
    {T U : Finset α} (ht : #T = 3) (hu : #U = 3) (htu : Disjoint T U) :
    spatialLink F g T U = spatialLink G g T U := by
  obtain ⟨a,b,c,h₁,h₂,h₃,rfl⟩ := card_eq_three.mp ht
  obtain ⟨d,x,y,h₄,h₅,h₆,rfl⟩ := card_eq_three.mp hu
  have h : [a,b,c].Nodup := by simp [h₁,h₂,h₃]
  have k : [d,x,y].Nodup := by simp [h₄,h₅,h₆]
  rw [cycle_sum g F h k, cycle_sum g G h k]
  apply closed_independent hs hF hG (cycle_closed hp h) (cycle_closed hp k)
    (cycle_on he) (cycle_on he)
  intro e he' f hf'
  obtain ⟨i,hi,j,hj,hij,he⟩ := cycle_member h he'
  obtain ⟨s,hs,t,ht,hst,hf⟩ := cycle_member k hf'
  have hit := disjoint_left.mp htu hi
  have hjt := disjoint_left.mp htu hj
  exact hd i j s t (by simp at *; grind) e he f hf

end
end LinkParity
