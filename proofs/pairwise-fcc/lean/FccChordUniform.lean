module

public import FccRebase
public import FccPacking
import FccSeries

/-! P25. Uniformity over all translated simplices by finite choice of anchored shapes. -/

public section

open Finset
open scoped Classical

namespace Fcc

private theorem movedEdge {e : Edge} {a : Point} (ha : a ∈ lattice)
    (he : unitBond e) : unitBond (Sym2.map (· + a) e) := by
  obtain ⟨i, hi, j, hj, hd, rfl⟩ := he
  exact ⟨_, add_mem_lattice hi ha, _, add_mem_lattice hj ha,
    by rw [add_sub_add_right_eq_sub, hd], Sym2.map_mk _ _ _⟩

private theorem movedDifferential (w : Point → Point) (a : Point) (c : Edge → ℝ) (E : Finset Edge) :
    ∑ e ∈ E.image (Sym2.map (· + a)), c (Sym2.map (· - a) e) * edgeForm w e =
      ∑ e ∈ E, c e * edgeForm (fun x => w (x + a)) e := by
  have hi : Function.Injective (fun x : Point => x + a) := fun _ _ => add_right_cancel
  rw [sum_image (Sym2.map.injective hi).injOn]
  refine sum_congr rfl ?_
  intro e _
  refine Sym2.inductionOn e ?_
  intro i j
  simp only [Sym2.map_mk, add_sub_cancel_right, edgeForm, Sym2.lift_mk, add_sub_add_right_eq_sub]

private theorem rebaseBound {K : ℝ} {S : Finset Point} (hs : meshSimplex S)
    {a : Point} (ha : a ∈ lattice) (hk : chordBound K (shifted a S)) : chordBound K S := by
  intro n hn
  obtain ⟨E, c, he, hm, hd⟩ := hk n hn
  refine ⟨E.image (Sym2.map (· + a)), fun e => c (Sym2.map (· - a) e), ?_, ?_, ?_⟩
  · intro e h
    obtain ⟨f, hf, rfl⟩ := mem_image.mp h
    refine ⟨movedEdge ha (he f hf).1, ?_⟩
    intro x hx z hz
    obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.mp hx
    have hb := (he f hf).2 y hy _ (shiftedHull a hz)
    rwa [← dist_sub_right _ z a, add_sub_cancel_right]
  · have hi : Function.Injective (fun x : Point => x + a) := fun _ _ => add_right_cancel
    have ht (e : Edge) : Sym2.map (· - a) (Sym2.map (· + a) e) = e := by
      rw [Sym2.map_map, show (fun x : Point => x - a) ∘ (· + a) = id by
        funext x; exact add_sub_cancel_right _ _, Sym2.map_id, id_eq]
    rw [sum_image (Sym2.map.injective hi).injOn]
    simpa only [ht] using hm
  intro w x hx y hy l hxy
  have hh := hd (fun z => w (z + a)) _ (shiftedHull a hx) _ (shiftedHull a hy) l
    (by rw [sub_sub_sub_cancel_right, hxy])
  rw [meshRebase hs ha w hx, meshRebase hs ha w hy] at hh
  rw [movedDifferential, hh]

/-- Finitely many grid vertices in a bounded region, obtained by doubling them
into the original lattice. -/
theorem gridFinite (R : ℝ) (hr : 0 ≤ R) : (gridNodes ∩ Metric.closedBall 0 R).Finite := by
  obtain ⟨_, _, hp⟩ := packingProof.1
  have hi : Function.Injective (fun x : Point => (2 : ℝ) • x) := smul_right_injective _ two_ne_zero
  refine Set.Finite.of_injOn ?_ hi.injOn (hp lattice latticeSpaced 0 (2 * R) (by positivity)).1
  intro x hx
  refine ⟨doubleLattice hx.1, ?_⟩
  simpa only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (two_pos : (0 : ℝ) < 2), mul_le_mul_iff_right₀ (two_pos : (0 : ℝ) < 2)] using hx.2

/-- There is a single positive bound for every cell, independent of its location. -/
theorem uniformChord : ∃ K : ℝ, 0 < K ∧ ∀ S, meshSimplex S → chordBound K S := by
  let F := gridFinite 1 zero_le_one
  let I := F.toFinset.powerset.filter meshSimplex
  have hg (S) (h : S ∈ I) : ∃ K, chordBound K S :=
    simplexChord (mem_filter.mp h).2
  choose! C hc using hg
  obtain ⟨M, hM⟩ := (I.finite_toSet.image C).bddAbove
  refine ⟨max 1 M, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro S hs
  obtain ⟨a, ha, hl⟩ := meshAnchor hs
  have hi : shifted a S ∈ I := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, shiftedMesh hs hl⟩
    intro x hx
    refine F.mem_toFinset.mpr ⟨(shiftedMesh hs hl).2.1 hx, ?_⟩
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
    exact meshDiameter hs hy ha
  intro n hn
  obtain ⟨E, c, he, hm, hd⟩ := rebaseBound hs hl (hc _ hi) n hn
  exact ⟨E, c, he, hm.trans ((hM (Set.mem_image_of_mem C hi)).trans (le_max_right _ _)), hd⟩

end Fcc
