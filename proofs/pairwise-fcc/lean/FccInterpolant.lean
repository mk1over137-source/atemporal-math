module

public import FccAffine
public import FccClassify

/-! One interpolation operator on the grid. Auxiliary values are the means of
the six neighbouring sites. The definition uses any containing simplex. -/

@[expose] public section

open Finset
open scoped Classical

noncomputable section

namespace Fcc

/-- Four nodes with all six reduced distances equal to zero. -/
def meshSimplex (S : Finset Point) : Prop :=
  S.card = 4 ∧ (S : Set Point) ⊆ gridNodes ∧ tightFace nodeWeight S

theorem meshFull {S : Finset Point} (hs : meshSimplex S) : fullSimplex S :=
  ⟨hs.1, tightIndependent nodeWeight S (fun x _ => nodeWeight_nonneg x) hs.2.2⟩

/-- A field of prescribed values at the original and auxiliary vertices. -/
def nodeField (w : Point → Point) (x : Point) : Point :=
  if x ∈ lattice then w x else (6 : ℝ)⁻¹ • ∑ z ∈ crossCell x, w z

/-- Interpolation on the union of the closed simplices. -/
def meshMap (w : Point → Point) (x : Point) : Point :=
  if h : ∃ S, meshSimplex S ∧ x ∈ convexHull ℝ (S : Set Point) then
    simplexMap (meshFull h.choose_spec.1) (nodeField w) x
  else nodeField w x

private theorem meanOnFace {S T : Finset Point} (hs : fullSimplex S) (ht : T ⊆ S)
    (w : Point → Point) (a : Point → ℝ) (ha : ∑ x ∈ T, a x = 1) :
    ∑ x ∈ T, a x • w x = simplexMap hs w (∑ x ∈ T, a x • x) := by
  have he (x : Point) : simplexMap hs w x = simplexMap hs w 0 + simplexSlope hs w x := by
    have hd := simplexDiff hs w x 0
    rw [sub_zero] at hd
    exact sub_eq_iff_eq_add'.mp hd
  rw [he]
  apply affineOnHull T _ _ w _ a ha
  intro x hx
  exact (simplexVertex hs w x (ht hx)).symm.trans (he x)

/-- The choice on shared faces, edges and vertices does not affect the value. -/
theorem meshOn {S : Finset Point} (hs : meshSimplex S)
    (w : Point → Point) {x : Point} (hx : x ∈ convexHull ℝ (S : Set Point)) :
    meshMap w x = simplexMap (meshFull hs) (nodeField w) x := by
  have h : ∃ T, meshSimplex T ∧ x ∈ convexHull ℝ (T : Set Point) := ⟨S, hs, hx⟩
  rw [meshMap, dite_eq_left h]
  have ht := h.choose_spec.1
  have hu (z : Point) (hz : z ∈ h.choose ∪ S) : z ∈ gridNodes :=
    (mem_union.mp hz).elim (fun h' => ht.2.1 h') (fun h' => hs.2.1 h')
  have hm := tightOverlap (fun z _ => nodeWeight_nonneg z)
    (fun y hy z hz => gridReduced (hu y hy) (hu z hz)) ht.2.2 hs.2.2 h.choose_spec.2 hx
  obtain ⟨a, _, ha, hr⟩ := mem_convexHull'.mp hm
  have he := (meanOnFace (meshFull ht) inter_subset_left (nodeField w) a ha).symm.trans
    (meanOnFace (meshFull hs) inter_subset_right (nodeField w) a ha)
  rw [hr] at he
  exact he

/-- Nodal data survive interpolation, including on shared faces. -/
theorem meshValue (w : Point → Point) (x : Point) (hn : x ∈ gridNodes) :
    meshMap w x = nodeField w x := by
  by_cases h : ∃ S, meshSimplex S ∧ x ∈ convexHull ℝ (S : Set Point)
  · obtain ⟨S, hs, hx⟩ := h
    · have ht : tightFace nodeWeight {x} := by
        intro i hi j hj hne
        simp only [mem_singleton] at hi hj
        exact (hne (hi.trans hj.symm)).elim
      have hu (z : Point) (hz : z ∈ S ∪ {x}) : z ∈ gridNodes := by
        rcases mem_union.mp hz with hz | hz
        · exact hs.2.1 hz
        simpa only [mem_singleton.mp hz] using hn
      have hr : x ∈ convexHull ℝ (({x} : Finset Point) : Set Point) :=
        subset_convexHull ℝ _ (mem_singleton_self x)
      have hi := tightOverlap (fun z _ => nodeWeight_nonneg z)
        (fun y hy z hz => gridReduced (hu y hy) (hu z hz)) hs.2.2 ht hx hr
      have hm : x ∈ S := by
        by_contra he
        rw [inter_singleton_of_notMem he, coe_empty, convexHull_empty] at hi
        exact hi
      exact (meshOn hs w hx).trans (simplexVertex _ _ _ hm)
  rw [meshMap, dite_eq_right h]

end Fcc
