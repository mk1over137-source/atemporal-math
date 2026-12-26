/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import CassonGaussLocal

/-! # Summing the four distinct blocks -/

namespace CassonGauss
open Finset Equiv Function PassageAtoms EightTrials
open scoped Classical
noncomputable section

variable {n : ℕ}

private theorem read_path {G : Type*} [AddCommGroup G] (A : Fin n → Fin n → G)
    (x : Finset (Block n)) (ω : Perm (Fin n)) (i : Block n) :
    path A (ω ∘ place i) (state x i) = ∑ j : Fin 3,
      let a := edge (shuffle x ω) (place i j.castSucc)
      A a.1 a.2 := by
  simp only [edge, next_place, read, Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero]
  cases state x i <;> rw [← add_assoc] <;> rfl

/-- The contribution of two chosen internal edges, one in each of two specified blocks. -/
def betweenEdges (C : Cross (Fin n)) (ω : Perm (Fin n)) (i k : Block n)
    (j : Fin 3 × Fin 3) : ℝ :=
  let a := edge ω (place i j.1.castSucc)
  let b := edge ω (place k j.2.castSucc)
  C a.1 a.2 b.1 b.2

private theorem pair_sum (C : Cross (Fin n)) (x : Finset (Block n))
    (ω : Perm (Fin n)) (i k : Block n) :
    pair C ω i k (state x i) (state x k) =
      ∑ j, betweenEdges C (shuffle x ω) i k j := by
  rw [pair, read_path, read_path, Fintype.sum_prod_type, Int.cast_sum]
  rw [sum_comm]
  simp only [Finset.sum_apply, Int.cast_sum, betweenEdges]

private abbrev Offsets := (Fin 3 × Fin 3) × (Fin 3 × Fin 3)

private def interleave : Offsets ≃ Tuple 3 where
  toFun t := ![t.1.1, t.2.1, t.1.2, t.2.2]
  invFun z := ((z 0,z 2),(z 1,z 3))
  left_inv _ := rfl
  right_inv z := by funext i; fin_cases i <;> rfl

private theorem sum_term (C : Cross (Fin n)) (tie : Tie n) (ω : Perm (Fin n))
    (x : Finset (Block n)) (q : Quad (Block n)) :
    term (q 0) (q 1) (q 2) (q 3) (pair (EightTrials.transpose C) ω (q 0) (q 2))
      (pair C ω (q 1) (q 3)) (state x) =
    ∑ s : Tuple 3, score C tie (pick q s) (edge (shuffle x ω) ∘ pick q s) := by
  rw [term, pair_sum, pair_sum, sum_mul_sum]
  let f (t : Offsets) :=
    betweenEdges (EightTrials.transpose C) (shuffle x ω) (q 0) (q 2) t.1 *
      betweenEdges C (shuffle x ω) (q 1) (q 3) t.2
  have H : ∑ t, f t = ∑ s : Tuple 3,
      score C tie (pick q s) (edge (shuffle x ω) ∘ pick q s) := by
    apply Fintype.sum_equiv interleave
    intro t
    rw [score, ite_eq_left (strict_pick _ _)]
    rfl
  rw [Fintype.sum_prod_type] at H
  exact H

theorem four_sum (C : Cross (Fin n)) (tie : Tie n) (ω : Perm (Fin n))
    (x : Finset (Block n)) :
    ordered (pair (EightTrials.transpose C) ω) (pair C ω) (state x) =
      ∑ p ∈ univ.filter (fun p : Tuple n => Monotone p) with ¬ #(visible p) ≤ 3,
        score C tie p (edge (shuffle x ω) ∘ p) := by
  let f (b : Quad (Block n) × Tuple 3) :=
    score C tie (pick b.1 b.2) (edge (shuffle x ω) ∘ pick b.1 b.2)
  trans ∑ b, f b
  · rw [ordered, Finset.sum_apply, Fintype.sum_prod_type]
    exact sum_congr rfl fun q _ => sum_term C tie ω x q
  · apply sum_bij (fun b _ => pick b.1 b.2)
    · exact fun b _ => mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(strict_pick _ _).monotone⟩,
        four_pick _ _⟩
    · exact fun _ _ _ _ h => Prod.ext (pick_inj h).1 (pick_inj h).2
    · intro p hp
      obtain ⟨hm,h⟩ := mem_filter.mp hp
      obtain ⟨q,s,rfl⟩ := exists_pick p (mem_filter.mp hm).2 h
      exact ⟨(q,s),mem_univ _,rfl⟩
    · exact fun _ _ => rfl

/-- The expansion holds for the full ordered sum, without any
assumption about the value assigned when visits share an edge. -/
theorem expansion (C : Cross (Fin n)) (tie : Tie n) : Expansion C (tourSum C tie) := by
  intro ω
  obtain ⟨R,hR,e⟩ := short_remainder C tie ω
  refine ⟨R,hR,?_⟩
  funext x
  have hr : remainder C tie (shuffle x ω) = R (state x) := congrFun e x
  rw [comp_apply, Pi.add_apply, ← hr, four_sum C tie, remainder, sum_filter_add_sum_filter_not]
  rfl

end
end CassonGauss
