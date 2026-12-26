/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import ShuffleFull
import ShufflePairScale

/-! # The order estimate from the local crossing identities -/

namespace ShuffleCS
open Equiv Finset Trigap
open scoped BigOperators
noncomputable section

/-- The local four-entry formula implies the order estimate on the
original experiment, including its unused slots. -/
theorem order_entries {N L : ℕ} (hL : 0 < L) (hN : L ≤ N)
    (F : Experiment (3*N) (Fin N) → ℝ) (r : ℝ)
    (l : Fin (3*N) → Fin (3*N) → ℝ) (m : Fin (3*N) → Fin N → ℝ)
    (hl : ∀ i j, l i j = l j i) {η : ℝ} (hη : 0 < η)
    (hf : ∀ ω, Opposites (orderSlots N L) ω.1 l m
      (fun x => F (experiment (orderSlots N L) ω x))) :
    ‖𝔼 y, phase (r * F y)‖ ^ 64 ≤
      (exceptional η (cutoff (N/L)) (pairTensor l m r)).dens +
      2 * Real.exp (-rate η (η^2/(8*36^2)) * L) := by
  apply experiment_order hL hN F r l m hl hη
  intro ω p
  exact fourth_evaluation _ _ _ _ _ p (hf ω)

/-- Closed event for a single row uniformly sampled from all ordered
triples of distinct labels, including the boundary of the torus arc. -/
def smallRows {n : ℕ} (M : ℝ) (t : Fin n → Fin n → Fin n → ℝ) :
    Finset (Fin 3 ↪ Fin n) :=
  univ.filter fun z => torus (t (z 0) (z 1) (z 2)) ≤ 1 / (4*M)

theorem smallRows_score {n : ℕ} (hn : 3 ≤ n) (M : ℝ) (t : Fin n → Fin n → Fin n → ℝ) :
    ((smallRows M t).dens : ℝ) + (𝔼 z : Fin 3 ↪ Fin n, score M t z) = 1 := by
  let : Nonempty (Fin 3 ↪ Fin n) := ⟨Fin.castLEEmb hn⟩
  rw [← expect_indicator_one,← expect_add_distrib]
  conv_rhs => rw [← Fintype.expect_const (ι := Fin 3 ↪ Fin n) (1 : ℝ)]
  apply expect_congr rfl
  intro z _
  simp only [score,Set.indicator,smallRows,mem_coe,mem_filter,mem_univ,true_and,Pi.one_apply]
  rcases lt_or_ge (1 / (4*M)) (torus (t (z 0) (z 1) (z 2))) with h | h
  · rw [ite_eq_right h.not_ge,ite_eq_left h,zero_add]
  · rw [ite_eq_left h,ite_eq_right h.not_gt,add_zero]

/-- The exceptional fraction is the probability of at least 1 − η of
the rows falling in the closed arc, as in the manuscript. -/
theorem exceptional_eq {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D] (hn : 3 ≤ n)
    (η M : ℝ) (t : Bits D → Fin n → Fin n → Fin n → ℝ) :
    exceptional η M t = univ.filter
      (fun d => 1 - η ≤ ((smallRows M (t d)).dens : ℝ)) := by
  ext d
  simp only [exceptional,mem_filter,mem_univ,true_and]
  constructor <;> intro h <;> linarith [smallRows_score hn M (t d)]

/-- One positive constant depending only on η works for every list size,
all admissible numbers of groups, every shuffle observable with the
specified local differences, and every real frequency. -/
theorem order_rows {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ {N L : ℕ}, 0 < L → L ≤ N →
      ∀ (F : Experiment (3*N) (Fin N) → ℝ) (r : ℝ)
        (l : Fin (3*N) → Fin (3*N) → ℝ) (m : Fin (3*N) → Fin N → ℝ),
      (∀ i j, l i j = l j i) →
      (∀ ω, Opposites (orderSlots N L) ω.1 l m
        (fun x => F (experiment (orderSlots N L) ω x))) →
      ‖𝔼 y, phase (r * F y)‖ ^ 64 ≤
        (univ.filter (fun d => 1 - η ≤
          ((smallRows (cutoff (N/L)) (pairTensor l m r d)).dens : ℝ))).dens +
        2 * Real.exp (-c * L) := by
  refine ⟨rate η (η^2/(8*36^2)),rate_pos hη (by positivity),?_⟩
  intro N L hL hN F r l m hl hf
  rw [← exceptional_eq (by omega : 3 ≤ 3*N)]
  exact order_entries hL hN F r l m hl hη hf

end
end ShuffleCS
