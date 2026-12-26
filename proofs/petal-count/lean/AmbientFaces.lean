/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof.
-/
import AmbientCorner
import AmbientChart

/-! # Moving the two triangular faces of a vacant interval -/

namespace PetalAmbient
noncomputable section

/-- The binding chart puts the chosen vacant arc in the first quadrant. -/
structure IntervalChart (a b : ℕ) where
  /-- Plane coordinates. -/
  f : Plane ≃ₜ Plane
  /-- Positive homogeneity. -/
  hom : ∀ (r : ℝ), 0 ≤ r → ∀ z, f (r • z) = r • f z
  /-- Image of the first boundary ray. -/
  left : ∃ r : ℝ, 0 < r ∧ f (dir a) = (r,0)
  /-- Image of the second boundary ray. -/
  right : ∃ r : ℝ, 0 < r ∧ f (dir b) = (0,r)

variable {a b p q : ℕ} {E : Set (ℕ × ℕ)}

/-- The shared base after undoing the binding chart. -/
def bridge (f : Plane ≃ₜ Plane) : Set Space :=
  {v | 0 ≤ (f v.1).1 ∧ 0 ≤ (f v.1).2 ∧ v.2 = 0}

private theorem image_bridge (f g : Plane ≃ₜ Plane)
    (hg : ∀ (r : ℝ), 0 ≤ r → ∀ z, g (r • z) = r • g z) :
    f.prodCongr g '' bridge f = xy := by
  have hg0 : g 0 = 0 := by simpa using hg 0 le_rfl 0
  ext v
  constructor
  · rintro ⟨⟨x,y⟩,⟨hx,hy,he⟩,rfl⟩
    change y = 0 at he
    subst y
    exact ⟨_,_,hx,hy,Prod.ext rfl hg0⟩
  · rintro ⟨x,y,hx,hy,rfl⟩
    refine ⟨(f.symm (x,y),0), ?_, ?_⟩
    · simpa [bridge] using And.intro hx hy
    · exact Prod.ext (f.apply_symm_apply _) hg0

private theorem edge_apply {f g : Plane ≃ₜ Plane}
    (hf : ∀ (r : ℝ), 0 ≤ r → ∀ z, f (r • z) = r • f z)
    (hg : ∀ (r : ℝ), 0 ≤ r → ∀ z, g (r • z) = r • g z)
    (i j : ℕ) (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (f.prodCongr g) (r • dir i,s • dir j) = (r • f (dir i),s • g (dir j)) :=
  Prod.ext (hf r hr _) (hg s hs _)

private theorem image_sides (c : IntervalChart a b) (g : Plane ≃ₜ Plane)
    (hg : ∀ (r : ℝ), 0 ≤ r → ∀ z, g (r • z) = r • g z) (gp : g (dir p) = (1,0)) :
    c.f.prodCongr g '' edge a p = xz ∧ c.f.prodCongr g '' edge b p = yz := by
  obtain ⟨d,hd,ha⟩ := c.left
  obtain ⟨e,he,hb⟩ := c.right
  constructor <;> ext v <;> constructor
  · rintro ⟨_,⟨r,s,hr,hs,rfl⟩,rfl⟩
    refine ⟨r*d,s,mul_nonneg hr hd.le,hs,?_⟩
    rw [edge_apply c.hom hg _ _ _ _ hr hs,ha,gp]
    simp
  · rintro ⟨x,z,hx,hz,rfl⟩
    have h := div_nonneg hx hd.le
    refine ⟨_,⟨x/d,z,h,hz,rfl⟩,?_⟩
    rw [edge_apply c.hom hg _ _ _ _ h hz,ha,gp]
    simp [hd.ne']
  · rintro ⟨_,⟨r,s,hr,hs,rfl⟩,rfl⟩
    refine ⟨r*e,s,mul_nonneg hr he.le,hs,?_⟩
    rw [edge_apply c.hom hg _ _ _ _ hr hs,hb,gp]
    simp
  · rintro ⟨y,z,hy,hz,rfl⟩
    have h := div_nonneg hy he.le
    refine ⟨_,⟨y/e,z,h,hz,rfl⟩,?_⟩
    rw [edge_apply c.hom hg _ _ _ _ h hz,hb,gp]
    simp [he.ne']

/-- Expand the base to the two edges meeting the page q. -/
theorem across_apex (c : IntervalChart a b)
    (free : ∀ i j, (i,j) ∈ E → j ≠ q ∧
      ((c.f (dir i)).1 ≤ 0 ∨ (c.f (dir i)).2 ≤ 0)) :
    Moves (bridge c.f ∪ carrier E) ((edge a q ∪ edge b q) ∪ carrier E) := by
  obtain ⟨g,hg,gq,ho⟩ := single_chart q
  obtain ⟨hx,hy⟩ := image_sides c g hg gq
  apply Moves.pull (c.f.prodCongr g) (fun r hr z =>
    Prod.ext (c.hom r hr z.1) (hg r hr z.2))
  rw [Set.image_union,Set.image_union,Set.image_union,image_bridge _ _ hg,hx,hy]
  apply expand
  rintro _ ⟨_,⟨i,j,he,r,s,hr,hs,rfl⟩,rfl⟩
  rw [edge_apply c.hom hg _ _ _ _ hr hs]
  obtain ⟨hj,h⟩ := free i j he
  have hz := mul_nonpos_of_nonneg_of_nonpos hs (ho j hj)
  exact h.imp (fun h' => add_nonpos (mul_nonpos_of_nonneg_of_nonpos hr h') hz)
    (fun h' => add_nonpos (mul_nonpos_of_nonneg_of_nonpos hr h') hz)

/-- Expand the replacement edge to the base and the edge incident to a. -/
theorem across_corner (c : IntervalChart a b)
    (free : ∀ i j, (i,j) ∈ E → (c.f (dir i)).1 ≤ 0 ∧
      (j ≠ p ∨ (c.f (dir i)).2 ≤ 0)) :
    Moves (edge b p ∪ carrier E) ((edge a p ∪ bridge c.f) ∪ carrier E) := by
  obtain ⟨g,hg,gp,ho⟩ := single_chart p
  obtain ⟨hx,hy⟩ := image_sides c g hg gp
  apply Moves.pull (c.f.prodCongr g) (fun r hr z =>
    Prod.ext (c.hom r hr z.1) (hg r hr z.2))
  rw [Set.image_union,Set.image_union,Set.image_union,image_bridge _ _ hg,hx,hy]
  apply corner
  rintro _ ⟨_,⟨i,j,he,r,s,hr,hs,rfl⟩,rfl⟩
  rw [edge_apply c.hom hg _ _ _ _ hr hs]
  obtain ⟨hi,h⟩ := free i j he
  have hx' := mul_nonpos_of_nonneg_of_nonpos hr hi
  exact h.imp (fun hj => add_nonpos (mul_nonpos_of_nonneg_of_nonpos hs (ho j hj)) hx')
    (fun hy' => add_nonpos (mul_nonpos_of_nonneg_of_nonpos hr hy') hx')

end
end PetalAmbient
