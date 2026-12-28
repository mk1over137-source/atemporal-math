module

public import FccStressProof
public import FccNonlinear

/-! P36. Ordered contacts and the unoriented edge stress differ by a factor of two. -/

public section

open scoped Classical

namespace Fcc

/-- The signed contact error regarded as a function on unoriented pairs. -/
noncomputable def contactChange (e : Edge) : ℝ := edgeLength id e - 1

/-- The order of the two endpoints does not affect the signed error. -/
theorem change_pair (x y : Point) : contactChange s(x, y) = dist x y - 1 := by
  rw [contactChange, pairLength, dist_comm]; rfl

/-- The small parameter controls the contact error in either orientation. -/
theorem abs_change {α : ℝ} {X : Finset Point} (hs : separated α X)
    (e : Edge) (he : e ∈ actualEdges α X) : |contactChange e| ≤ α := by
  obtain ⟨⟨x,y⟩, h, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨hm, hu⟩ := Finset.mem_filter.mp h
  obtain ⟨hx, hy, hn⟩ := Finset.mem_offDiag.mp hm
  change dist x y ≤ _ at hu
  rw [change_pair]
  exact abs_le.mpr ⟨by linarith [hs x hx y hy hn], by linarith⟩

private theorem contact_fiber (α : ℝ) (X : Finset Point)
    (e : Edge) (he : e ∈ actualEdges α X) :
    (∑ p ∈ (X.offDiag.filter fun p => dist p.1 p.2 ≤ 1 + α).filter
      (fun p => s(p.1, p.2) = e), (dist p.1 p.2 - 1)) = 2 * contactChange e := by
  obtain ⟨⟨x,y⟩, h, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨hm, hu⟩ := Finset.mem_filter.mp h
  obtain ⟨hx, hy, hn⟩ := Finset.mem_offDiag.mp hm
  change x ≠ y at hn
  change dist x y ≤ _ at hu
  have hf : (X.offDiag.filter fun p => dist p.1 p.2 ≤ 1 + α).filter
      (fun p => s(p.1, p.2) = s(x, y)) = {(x, y), (y, x)} := by
    ext ⟨i,j⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, Sym2.eq_iff, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    apply and_iff_right_of_imp
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨⟨hx, hy, hn⟩, hu⟩
    · exact ⟨⟨hy, hx, hn.symm⟩, (dist_comm _ _).le.trans hu⟩
  change (∑ p ∈ (X.offDiag.filter fun p => dist p.1 p.2 ≤ 1 + α).filter
      (fun p => s(p.1, p.2) = s(x, y)), (dist p.1 p.2 - 1)) = 2 * contactChange s(x, y)
  rw [hf, Finset.sum_insert (by simp [hn]), Finset.sum_singleton, change_pair]
  simp [dist_comm y x, two_mul]

/-- Ordered rows count a single unoriented edge twice. -/
theorem orderedChanges (α : ℝ) (X : Finset Point) :
    (∑ x ∈ X, ∑ y ∈ contacts α X x, (dist x y - 1)) =
      2 * ∑ e ∈ actualEdges α X, contactChange e := by
  let D := X.offDiag.filter fun p => dist p.1 p.2 ≤ 1 + α
  have hh : D = (X ×ˢ X).filter (fun p => p.2 ≠ p.1 ∧ dist p.1 p.2 ≤ 1 + α) := by
    ext p
    simp only [D, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag, ne_comm (a := p.2)]
    tauto
  have hm (p : Point × Point) (hp : p ∈ D) : s(p.1,p.2) ∈ actualEdges α X :=
    Finset.mem_image_of_mem (fun p => s(p.1,p.2)) hp
  have h := Finset.sum_fiberwise_of_maps_to hm (fun p => dist p.1 p.2 - 1)
  rw [Finset.mul_sum, ← Finset.sum_congr rfl (contact_fiber α X), h, hh,
    Finset.sum_filter, Finset.sum_product]
  simp only [contacts, Finset.sum_filter]

end Fcc
