/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import ShufflePairBound

/-! # The order estimate at the manuscript scales -/

namespace ShuffleCS
open Equiv Finset Trigap
open scoped BigOperators
noncomputable section

/-- Integer cutoff for a list of length k. -/
def cutoff (k : ℕ) : ℝ := Nat.sqrt (k^3)

theorem cutoff_eq (k : ℕ) : cutoff k = (⌊(k : ℝ) ^ (3/2 : ℝ)⌋₊ : ℝ) := by
  have h : (k : ℝ) ^ (3/2 : ℝ) = Real.sqrt ((k^3 : ℕ) : ℝ) := by
    rw [Nat.cast_pow,Real.sqrt_eq_rpow,← Real.rpow_natCast_mul (by positivity)]
    norm_num
  rw [h,Real.nat_floor_real_sqrt_eq_nat_sqrt]
  rfl

theorem cutoff_pos {k : ℕ} (hk : 0 < k) : 0 < cutoff k := by
  exact Nat.cast_pos.mpr (Nat.sqrt_pos.mpr (pow_pos hk 3))

theorem cutoff_sq (k : ℕ) :
    cutoff k ^ 2 ≤ (Fintype.card (Fin k × Fin k × Fin k) : ℝ) := by
  simp only [cutoff,Fintype.card_prod,Fintype.card_fin]
  exact_mod_cast (Nat.sqrt_le' (k^3)).trans_eq (by ring : k^3 = k * (k * k))

theorem slots_fit (N L : ℕ) : L*3*(N/L) ≤ 3*N := by
  rw [mul_comm L, mul_assoc]
  exact Nat.mul_le_mul_left 3 (Nat.mul_div_le N L)

/-- The three lists in every group cover the first 3L floor(N/L) slots. -/
def orderSlots (N L : ℕ) : Fin 3 × Fin L × Fin (N/L) ↪ Fin (3*N) :=
  slots (slots_fit N L)

theorem slots_cover {N L : ℕ} (hL : 0 < L) (hN : L ≤ N) :
    3*N ≤ 6 * Fintype.card (Fin L) * Fintype.card (Fin (N/L)) := by
  have h1 := Nat.div_add_mod N L
  have h2 := Nat.mod_lt N hL
  have h3 : L ≤ L * (N/L) := Nat.le_mul_of_pos_right L (Nat.div_pos hN hL)
  simp only [Fintype.card_fin,mul_assoc]
  omega

/-- All scale conditions follow from the list sizes. The sole structural
input beyond link symmetry is the fourth difference formula for each
fixed pair of order vectors. -/
theorem experiment_order {N L : ℕ} (hL : 0 < L) (hN : L ≤ N)
    (F : Experiment (3*N) (Fin N) → ℝ) (r : ℝ)
    (l : Fin (3*N) → Fin (3*N) → ℝ) (m : Fin (3*N) → Fin N → ℝ)
    (hl : ∀ i j, l i j = l j i) {η : ℝ} (hη : 0 < η)
    (hf : ∀ ω p s t, four (fun x => F (experiment (orderSlots N L) ω x)) p s t =
      fourthSum (orderSlots N L) ω.1 l m p s t) :
    ‖𝔼 y, phase (r * F y)‖ ^ 64 ≤
      (exceptional η (cutoff (N/L)) (pairTensor l m r)).dens +
      2 * Real.exp (-rate η (η^2/(8*36^2)) * L) := by
  have hk := Nat.div_pos hN hL
  let : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  let : Nonempty (Fin (N/L)) := ⟨⟨0,hk⟩⟩
  simpa only [Fintype.card_fin] using
    experiment_bound (orderSlots N L) F r l m hl hη (cutoff_pos hk) (cutoff_sq _)
      (slots_cover hL hN) hf

end
end ShuffleCS
