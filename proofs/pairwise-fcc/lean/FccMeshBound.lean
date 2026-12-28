module

public import FccMesh
import all FccDiscrete
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! Bound the number of occupied mesh cells by counting incidences between projected
pairs and their witnessing sites, then applying the finite Loomis–Whitney inequality. -/

public section

namespace Fcc

open scoped Classical

/-- Each projected pair has two distinct sites. Each site can witness at most 201² pairs. -/
private theorem gridPairBound (D : Finset Point) (P : Finset (ℤ × ℤ)) (i j : Fin 3)
    (hw : ∀ p ∈ P, ∃ z w : Point, z ≠ w ∧
      gridWitness D i j p.1 p.2 z ∧ gridWitness D i j p.1 p.2 w) :
    2 * P.card ≤ 201^2 * D.card := by
  let R := fun (p : ℤ × ℤ) z => gridWitness D i j p.1 p.2 z
  rw [mul_comm 2, mul_comm (201^2)]
  refine Finset.card_mul_le_card_mul R ?_ ?_
  · intro p hp
    obtain ⟨z, w, hne, hz, hw⟩ := hw p hp
    exact Finset.one_lt_card_iff.mpr ⟨z, w, (Finset.mem_bipartiteAbove R).mpr ⟨hz.1, hz⟩,
      (Finset.mem_bipartiteAbove R).mpr ⟨hw.1, hw⟩, hne⟩
  · intro z _
    let I := fun r => Finset.Icc (gridIndex z r - 100) (gridIndex z r + 100)
    have hI (r) : (I r).card = 201 := by
      unfold I
      rw [Int.card_Icc]
      omega
    have hsub : P.bipartiteBelow R z ⊆ I i ×ˢ I j := by
      intro p hp
      obtain ⟨_, _, hi, hj⟩ := (Finset.mem_bipartiteBelow R).mp hp
      rw [abs_le] at hi hj
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      omega
    refine (Finset.card_le_card hsub).trans_eq ?_
    rw [Finset.card_product, hI, hI, sq]

/-- Two witnesses per coordinate pair give a factor of eight across the three projections. -/
theorem cloudBound (D : Finset Point) (C : Set (Fin 3 → ℤ)) (hC : C.Finite)
    (hw : ∀ c ∈ C, ∀ i j : Fin 3, ∃ z w : Point, z ≠ w ∧
      gridWitness D i j (c i) (c j) z ∧ gridWitness D i j (c i) (c j) w) :
    8 * C.ncard^2 ≤ (201^2 * D.card)^3 := by
  let P := fun i j => hC.toFinset.image fun c => (c i, c j)
  have hp (i j) : 2 * (P i j).card ≤ 201^2 * D.card := by
    apply gridPairBound D (P i j) i j
    intro p h
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h
    exact hw c (hC.mem_toFinset.mp hc) i j
  have h : hC.toFinset.card ^ 2 ≤ (P 0 1).card * ((P 0 2).card * (P 1 2).card) := by
    apply three_projections hC.toFinset (· 0) (· 1) (· 2)
    intro x _ y _ h₀ h₁ h₂
    funext k
    fin_cases k <;> assumption
  rw [Set.ncard_eq_toFinset_card C hC]
  refine (Nat.mul_le_mul_left 8 h).trans ?_
  calc
    _ = 2 * (P 0 1).card * (2 * (P 0 2).card * (2 * (P 1 2).card)) := by ring
    _ ≤ _ := by
      rw [pow_succ' _ 2, sq (201^2 * D.card)]
      exact Nat.mul_le_mul (hp 0 1) (Nat.mul_le_mul (hp 0 2) (hp 1 2))

end Fcc
