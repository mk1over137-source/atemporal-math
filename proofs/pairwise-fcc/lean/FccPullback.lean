module

public import FccCharts

/-! P26. Transport of bond differentials and their supporting edges under isometries. -/

public section

open scoped Classical

namespace Fcc

/-- Transport a representation by transforming the velocity field and reindexing its edges. -/
theorem pullRepresentation (R : OrthogonalMap) (v : Point) (E : Finset Edge) (c : Edge → ℝ)
    (h : represents (R v) E c) :
    represents v (E.image (Sym2.map R.symm)) (fun e => c (Sym2.map R e)) := by
  intro w
  let W := fun x => R (w (R.symm x))
  have hv : longForm v w = longForm (R v) W := by
    dsimp only [longForm, W]
    rw [R.symm_apply_apply, map_zero, ← map_sub, R.inner_map_map, R.norm_map]
  rw [hv, h W, Finset.sum_image (Sym2.map.injective R.symm.injective).injOn]
  refine Finset.sum_congr rfl fun e _ => ?_
  refine Sym2.inductionOn e ?_
  intro i j
  simp only [Sym2.map_mk, R.apply_symm_apply, edgeForm, Sym2.lift_mk, W]
  rw [← map_sub, ← map_sub, R.symm.inner_map_eq_flip]
  rfl

/-- Pull back a unit lattice edge and its endpoint distances to the bond segment. -/
theorem pullEdge (R : OrthogonalMap) (hR : R '' lattice = lattice) (v : Point) (e : Edge)
    (h : unitBond (Sym2.map R e) ∧ nearSegment (R v) (Sym2.map R e)) :
    unitBond e ∧ nearSegment v e := by
  obtain ⟨⟨a, ha, b, hb, hlen, he⟩, hnear⟩ := h
  constructor
  · rw [← hR] at ha hb
    obtain ⟨i, hi, rfl⟩ := ha
    obtain ⟨j, hj, rfl⟩ := hb
    rw [← map_sub, R.norm_map] at hlen
    refine ⟨i, hi, j, hj, hlen, Sym2.map.injective R.injective ?_⟩
    rw [he, Sym2.map_mk]
  · intro x hx
    obtain ⟨t, ht, hd⟩ := hnear (R x) (Sym2.mem_map.mpr ⟨x, hx, rfl⟩)
    rw [← map_smul, R.isometry.dist_eq] at hd
    exact ⟨t, ht, hd⟩

end Fcc
