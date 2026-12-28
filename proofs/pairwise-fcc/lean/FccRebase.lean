module

public import FccCellChord

/-! Rebase a simplicial chart at a lattice site. Both the vertex values at
centres and the closed-face interpolation commute with this change. -/

@[expose] public section

open Finset
open scoped Classical

noncomputable section

namespace Fcc

/-- Coordinates relative to the specified lattice site. -/
def shifted (a : Point) (S : Finset Point) : Finset Point := S.image (· - a)

theorem sub_site_iff {a : Point} (ha : a ∈ lattice) (x : Point) :
    x - a ∈ lattice ↔ x ∈ lattice :=
  ⟨fun hx => by simpa using add_mem_lattice hx ha, fun hx => sub_mem_lattice hx ha⟩

private theorem sub_grid {a x : Point} (ha : a ∈ lattice) (hx : x ∈ gridNodes) :
    x - a ∈ gridNodes := by
  obtain ⟨b, rfl⟩ := lattice_nodes ha
  obtain ⟨c, rfl⟩ := hx
  exact ⟨_, meshPoint_sub c b⟩

theorem shiftedMesh {S : Finset Point} (hs : meshSimplex S) {a : Point} (ha : a ∈ lattice) :
    meshSimplex (shifted a S) := by
  have hi : Function.Injective (fun x : Point => x - a) := fun _ _ h => sub_left_inj.mp h
  refine ⟨(card_image_of_injective _ hi).trans hs.1, ?_, ?_⟩
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    exact sub_grid ha (hs.2.1 hz)
  intro x hx y hy he
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hy
  have hne : p ≠ q := fun h => he (congrArg (· - a) h)
  simpa only [reducedDist, dist_sub_right, nodeWeight, sub_site_iff ha] using hs.2.2 p hp q hq hne

private theorem sub_nodes {a : Point} (ha : a ∈ lattice) (w : Point → Point)
    (x : Point) (hx : x ∈ gridNodes) :
    nodeField (fun y => w (y + a)) (x - a) = nodeField w x := by
  unfold nodeField
  by_cases hl : x ∈ lattice
  · rw [ite_eq_left ((sub_site_iff ha x).mpr hl), ite_eq_left hl]
    simp
  have ho := mt (sub_site_iff ha x).mp hl
  rw [ite_eq_right hl, ite_eq_right ho]
  have h (z : Point) : z - a ∈ crossCell (x - a) ↔ z ∈ crossCell x := by
    rw [(crossSpec (sub_grid ha hx) ho).2, (crossSpec hx hl).2, sub_site_iff ha, dist_sub_right]
  have h' (z : Point) : z ∈ crossCell (x - a) ↔ z + a ∈ crossCell x := by
    simpa using h (z + a)
  congr 1
  exact sum_nbij' (· + a) (· - a) (fun z => (h' z).mp) (fun z => (h z).mpr)
    (fun z _ => add_sub_cancel_right z a) (fun z _ => sub_add_cancel z a) (fun _ _ => rfl)

theorem shiftedHull {S : Finset Point} {x : Point} (a : Point)
    (hx : x ∈ convexHull ℝ (S : Set Point)) :
    x - a ∈ convexHull ℝ (shifted a S : Set Point) := by
  obtain ⟨c, hc, hsum, hm⟩ := mem_convexHull'.mp hx
  have hg : ∑ y ∈ S, c y • (y - a) = x - a := by
    simp_rw [smul_sub, sum_sub_distrib, ← sum_smul, hsum, one_smul, hm]
  rw [← hg]
  exact (convex_convexHull ℝ _).sum_mem hc hsum
    (fun _ hy => subset_convexHull ℝ _ (mem_image_of_mem _ hy))

theorem meshRebase {S : Finset Point} (hs : meshSimplex S) {a : Point} (ha : a ∈ lattice)
    (w : Point → Point) {x : Point} (hx : x ∈ convexHull ℝ (S : Set Point)) :
    meshMap (fun y => w (y + a)) (x - a) = meshMap w x := by
  let W := fun y => w (y + a)
  obtain ⟨A, b, hf⟩ := meshAffine hs w
  obtain ⟨D, d, hg⟩ := meshAffine (shiftedMesh hs ha) W
  have he (z : Point) (hz : z ∈ convexHull ℝ (S : Set Point)) :
      meshMap W (z - a) = d - D a + D z := by
    rw [hg _ (shiftedHull a hz), map_sub]
    abel
  have hh (z : Point) (hz : z ∈ S) : meshMap w z = d - D a + D z := by
    have hn := hs.2.1 hz
    rw [← he z (subset_convexHull ℝ (S : Set Point) hz), meshValue w z hn,
      meshValue W _ (sub_grid ha hn)]
    exact (sub_nodes ha w z hn).symm
  obtain ⟨c, _, hs', hm⟩ := mem_convexHull'.mp hx
  have h₁ := affineOnHull _ _ _ _ hh c hs'
  have h₂ := affineOnHull S b A (meshMap w)
    (fun z hz => hf z (subset_convexHull ℝ _ hz)) c hs'
  rw [hm] at h₁ h₂
  exact (he x hx).trans (h₁.symm.trans (h₂.trans (hf x hx).symm))

end Fcc
