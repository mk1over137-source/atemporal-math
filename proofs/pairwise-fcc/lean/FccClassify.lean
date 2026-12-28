module

public import FccCross
public import FccOpposites
public import FccAxes

/-! Every octahedron in the frozen distance specification is the cross at an
odd grid point. This includes cells not selected by an earlier covering choice. -/

public section

open Finset

namespace Fcc

private theorem halfRadius {x y o : Point}
    (h : y - x = (2 : ℝ) • (y - o)) (hd : dist x y = Real.sqrt 2) :
    dist y o ^ 2 = 1 / 2 := by
  rw [dist_comm, dist_eq_norm, h, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos,
    ← dist_eq_norm] at hd
  have he := congrArg (fun t : ℝ => t ^ 2) hd
  change (2 * dist y o) ^ 2 = Real.sqrt 2 ^ 2 at he
  rw [Real.sq_sqrt two_pos.le] at he
  nlinarith

private theorem crossNode {x y o : Point} (hx : x ∈ lattice) (hy : y ∈ lattice)
    (hd : dist x y = Real.sqrt 2) (h : y - x = (2 : ℝ) • (y - o)) :
    o ∈ gridNodes ∧ o ∉ lattice := by
  have hh := halfGrid (sub_mem_lattice hy hx) (by rw [← dist_eq_norm, dist_comm, hd])
  rw [h, inv_smul_smul₀ two_ne_zero] at hh
  constructor
  · obtain ⟨a, ha⟩ := lattice_nodes hy
    obtain ⟨b, hb⟩ := hh
    exact ⟨a - b, by rw [meshPoint_sub, ha, hb, sub_sub_cancel]⟩
  · intro ho
    exact nearestOutside (by rw [← dist_eq_norm]; exact halfRadius h hd) (sub_mem_lattice hy ho)

/-- Recover the unique centre and its full vertex set from the six-site alternative. -/
theorem classifyCross (P : Finset Point) (hP : unitCell P) (hl : (P : Set Point) ⊆ lattice)
    (hn : P.card = 6) :
    ∃ c ∈ gridNodes, c ∉ lattice ∧ P = crossCell c := by
  rcases hP with ht | ho
  · omega
  obtain ⟨p, q, hmem, hd, he⟩ := octaPairs P ho
  obtain ⟨c, b, hb⟩ := octaAxes p q hd he
  have rel (i : Fin 3) : q i - p i = (2 : ℝ) • (q i - c) := by
    rw [(hb i).1, (hb i).2, two_smul]
    abel
  have hp : p 0 ∈ P := (hmem _).mpr ⟨0, Or.inl rfl⟩
  have hq : q 0 ∈ P := (hmem _).mpr ⟨0, Or.inr rfl⟩
  obtain ⟨hc, hu⟩ := crossNode (hl hp) (hl hq) (hd 0) (rel 0)
  refine ⟨c, hc, hu, eq_of_subset_of_card_le ?_ (by rw [(crossSpec hc hu).1, hn])⟩
  intro x hx
  refine ((crossSpec hc hu).2 x).mpr ⟨hl hx, ?_⟩
  obtain ⟨i, rfl | rfl⟩ := (hmem x).mp hx
  · apply halfRadius (x := q i) _ ((dist_comm _ _).trans (hd i))
    rw [(hb i).1, (hb i).2, two_smul]
    abel
  exact halfRadius (rel i) (hd i)

end Fcc
