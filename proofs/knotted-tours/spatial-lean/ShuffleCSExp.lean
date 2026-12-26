/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import ShuffleCSRows

/-! # Exponential saving from marked triples

Averaging the clipped energy over every group directly retains a
fraction of the marked triples. No selection of heavy groups is needed. -/

namespace ShuffleCS
open Convexity Finset ComplexConjugate Trigap
open scoped BigOperators
noncomputable section

variable {A B C I : Type*} [Fintype A] [Fintype B] [Fintype C]

/-- Triples outside the small interval around the nearest integer. -/
def marked (M : ℝ) (t : A → B → C → ℝ) : Finset (A × B × C) :=
  univ.filter fun p => 1 / (4*M) < torus (t p.1 p.2.1 p.2.2)

private theorem marked_mass {M : ℝ} (hM : 0 < M) (t : A → B → C → ℝ) :
    (#(marked M t) : ℝ) ≤ 16 * M^2 * mass t := by
  let e (p : A × B × C) := torus (t p.1 p.2.1 p.2.2) ^ 2
  have h (p : A × B × C) (hp : p ∈ marked M t) : 1 ≤ 16 * M^2 * e p := by
    have ha := (div_lt_iff₀ (by positivity : 0 < 4*M)).mp (mem_filter.mp hp).2
    have hb := pow_le_pow_left₀ zero_le_one ha.le 2
    unfold e
    linarith only [hb]
  have hu := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,mul_one,←mul_sum] at hu
  refine hu.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have he : mass t = ∑ p, e p := by simp only [mass,e,Fintype.sum_prod_type]
  rw [he]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

private theorem mass_nonneg (t : A → B → C → ℝ) : 0 ≤ mass t :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

private theorem marked_clip {M : ℝ} (hM : 0 < M) (hV : M^2 ≤ Fintype.card (A × B × C))
    (t : A → B → C → ℝ) :
    (#(marked M t) : ℝ) ≤ 4 * Fintype.card (A × B × C) * min 1 (4 * mass t) := by
  rcases le_total 1 (4 * mass t) with h|h
  · rw [min_eq_left h,mul_one]
    have hc : (#(marked M t) : ℝ) ≤ Fintype.card (A × B × C) := by
      exact_mod_cast card_le_univ (marked M t)
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (A × B × C))]
  · rw [min_eq_right h]
    linarith only [marked_mass hM t,mul_le_mul_of_nonneg_right hV (mass_nonneg t)]

variable [DecidableEq A] [DecidableEq B] [DecidableEq C] [Fintype I]

theorem masked_product_le (t : I → A → B → C → ℝ) : ∏ i, masked (t i) ≤ 1 := by
  refine prod_le_one₀ (fun _ _ => masked_nonneg _) fun i _ => (masked_gap _).trans ?_
  have h := mass_nonneg (t i)
  exact sub_le_self _ (by positivity)

/-- With L groups and V triples per group, at least ηLV/2 marked triples
yield an exponential bound, uniformly in all the coefficients. -/
theorem marked_product (t : I → A → B → C → ℝ) {η M : ℝ}
    (hM : 0 < M) (hV : M^2 ≤ Fintype.card (A × B × C))
    (h : η * Fintype.card I * Fintype.card (A × B × C) / 2 ≤
      ∑ i, (#(marked M (t i)) : ℝ)) :
    ∏ i, masked (t i) ≤ Real.exp (-(η / 36864) * Fintype.card I) := by
  have hs := h.trans (sum_le_sum fun i _ => marked_clip hM hV (t i))
  rw [←mul_sum] at hs
  have hp : 0 < (Fintype.card (A × B × C) : ℝ) := (sq_pos_of_pos hM).trans_le hV
  have hc : η * Fintype.card I / 8 ≤ ∑ i, min 1 (4 * mass (t i)) := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [hs]
  let b (i : I) := -(1/4608 : ℝ) * min 1 (4 * mass (t i))
  have hb (i : I) : masked (t i) ≤ Real.exp (b i) := by
    apply (masked_gap _).trans
    exact le_trans (by unfold b; linarith) (Real.add_one_le_exp (b i))
  apply (prod_le_prod₀ (fun _ _ => masked_nonneg _) (fun i _ => hb i)).trans
  rw [←Real.exp_sum,Real.exp_le_exp]
  unfold b
  rw [←mul_sum]
  linarith only [hc]

end
end ShuffleCS
