module

public import FccInterpolant

/-! Check both clauses of the frozen interpolation condition, universally over
the distance-defined cells of the lattice. -/

public section

open Finset
open scoped Classical

namespace Fcc

theorem tetraSimplex {S : Finset Point} (hn : S.card = 4) (hl : (S : Set Point) ⊆ lattice)
    (hk : unitClique S) : meshSimplex S := by
  refine ⟨hn, hl.trans lattice_nodes, ?_⟩
  intro x hx y hy he
  rw [reducedDist, hk x hx y hy he]
  norm_num [nodeWeight, hl hx, hl hy]

theorem crossSimplex {c : Point} (hc : c ∈ gridNodes) (ho : c ∉ lattice)
    {F : Finset Point} (hf : F ⊆ crossCell c) (hn : F.card = 3) (hk : unitClique F) :
    meshSimplex (insert c F) := by
  have hm (x : Point) (hx : x ∈ F) := ((crossSpec hc ho).2 x).mp (hf hx)
  have hne : c ∉ F := fun h => ho (hm c h).1
  refine ⟨by rw [card_insert_of_notMem hne, hn], ?_, ?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hc
    exact lattice_nodes (hm x hx).1
  intro x hx y hy he
  rcases mem_insert.mp hx with hxc | hxf <;> rcases mem_insert.mp hy with hyc | hyf
  · exact (he (hxc.trans hyc.symm)).elim
  · rw [hxc, reducedDist, dist_comm, (hm y hyf).2]
    norm_num [nodeWeight, ho, (hm y hyf).1]
  · rw [hyc, reducedDist, (hm x hxf).2]
    norm_num [nodeWeight, ho, (hm x hxf).1]
  rw [reducedDist, hk x hxf y hyf he]
  norm_num [nodeWeight, (hm x hxf).1, (hm y hyf).1]

theorem meshAffine {S : Finset Point} (hs : meshSimplex S) (w : Point → Point) :
    affinePiece (meshMap w) S := by
  refine ⟨simplexSlope (meshFull hs) (nodeField w), simplexMap (meshFull hs) (nodeField w) 0,
    fun x hx => ?_⟩
  have hd := simplexDiff (meshFull hs) (nodeField w) x 0
  rw [sub_zero] at hd
  exact (meshOn hs w hx).trans (sub_eq_iff_eq_add'.mp hd)

theorem meshAtSites (w : Point → Point) : Set.EqOn (meshMap w) w lattice := by
  intro x hx
  rw [meshValue w x (lattice_nodes hx), nodeField, ite_eq_left hx]

/-- Global vertex agreement and affine interpolation on every allowed cell.
The centre in the octahedral clause is the arithmetic mean of the six images. -/
theorem meshInterpolation (w : Point → Point) :
    Set.EqOn (meshMap w) w lattice ∧ ∀ P : Finset Point, unitCell P →
    (P : Set Point) ⊆ lattice → interpolates (meshMap w) P := by
  refine ⟨meshAtSites w, ?_⟩
  intro P hu hl
  constructor
  · intro hn
    rcases hu with ht | ho
    · exact meshAffine (tetraSimplex hn hl ht.2) w
    omega
  intro hn
  obtain ⟨c, hc, ho, rfl⟩ := classifyCross P hu hl hn
  dsimp only
  rw [crossMean hc ho]
  constructor
  · rw [meshValue w c hc, nodeField, ite_eq_right ho]
    exact congrArg (fun x : Point => (6 : ℝ)⁻¹ • x)
      (sum_congr rfl fun x hx => (meshAtSites w (((crossSpec hc ho).2 x).mp hx).1).symm)
  exact fun _ hf hk hu' => meshAffine (crossSimplex hc ho hf hk hu') w

end Fcc
