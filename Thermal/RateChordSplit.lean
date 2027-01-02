/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateProjections

@[expose] public section

/-!
# Splitting off a distinguished label

The sum identity even holds at collisions with Lean's real logarithm.
Positive powers and log densities below are evaluated away from them.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius
open scoped ComplexConjugate

variable {m n : ℕ} {a b : ℂ} {γ : ℝ} {x : Fin (m + 1) → Circle}

private theorem all_pairs (y : Fin n → Circle) :
    2 * pairSum y = ∑ j, ∑ k, -log (dist (y j) (y k)) := by
  rw [← Cayley.ordered_sum]
  simp [Finset.sum_erase_eq_sub]

/-- The cross terms are counted exactly once. -/
theorem pairSum_split (i : Fin (m + 1)) (x : Fin (m + 1) → Circle) :
    pairSum x = pairSum (others i x) - ∑ j, log (dist (x i) (others i x j)) := by
  have h := all_pairs x
  rw [Fin.sum_univ_succAbove _ i] at h
  have row (r : Fin (m + 1)) :
      (∑ k, -log (dist (x r) (x k))) =
        -log (dist (x r) (x i)) + ∑ j, -log (dist (x r) (others i x j)) :=
    Fin.sum_univ_succAbove _ i
  simp_rw [row] at h
  rw [dist_self, log_zero, neg_zero, zero_add, Finset.sum_add_distrib] at h
  have cross (j : Fin m) : dist (x (i.succAbove j)) (x i) = dist (x i) (others i x j) :=
    dist_comm _ _
  have hp : (∑ j, ∑ k, -log (dist (x (i.succAbove j)) (others i x k))) =
      2 * pairSum (others i x) := (all_pairs (others i x)).symm
  rw [hp] at h
  simp_rw [cross, Finset.sum_neg_distrib] at h
  linarith

theorem others_injective (i : Fin (m + 1)) (hx : Function.Injective x) :
    Function.Injective (others i x) :=
  hx.comp Fin.succAbove_right_injective

theorem joint_pos (i : Fin (m + 1)) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (γ : ℝ)
    (hx : Function.Injective (others i x)) : 0 < joint i a hb γ x := by
  have hi : Function.Injective (shifts hb (others i x)) := (shift_left hb).injective.comp hx
  exact mul_pos (poissonP_pos ha _) (mul_pos (jac_pos hb _)
    (mul_pos (by positivity) (rpow_pos_of_pos (chordProduct_pos hi) _)))

theorem log_poissonP (ha : ‖a‖ < 1) (z : Circle) :
    log (poissonP a z) = -log (2 * π) + log (K a z) := by
  rw [poissonP, log_mul (inv_pos.mpr two_pi_pos).ne' (K_pos ha z).ne', log_inv]

theorem log_ensembleAt (γ : ℝ) (hb : ‖b‖ < 1) {y : Fin m → Circle}
    (hy : Function.Injective y) :
    log (ensembleAt m γ hb y) = Sharp.D m γ - 2 * γ * pairSum y +
      (1 + γ * (m - 1 : ℝ)) * ∑ j, log (K b (y j)) := by
  have hi : Function.Injective (shifts hb y) := (shift_left hb).injective.comp hy
  have hp : 0 < Sharp.P m γ (shifts hb y) :=
    mul_pos (by positivity) (rpow_pos_of_pos (chordProduct_pos hi) _)
  rw [ensembleAt, log_mul (jac_pos hb y).ne' hp.ne', Sharp.log_P γ hi, ← log_jac hb]
  linear_combination -γ * pair_change hb hy

theorem log_joint (i : Fin (m + 1)) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (γ : ℝ)
    (hx : Function.Injective (others i x)) :
    log (joint i a hb γ x) = -log (2 * π) + log (K a (x i)) + Sharp.D m γ -
      2 * γ * pairSum (others i x) +
        (1 + γ * (m - 1 : ℝ)) * ∑ j, log (K b (others i x j)) := by
  have hq := joint_pos i ha hb γ hx
  unfold joint at hq ⊢
  rw [log_mul (poissonP_pos ha _).ne' (pos_of_mul_pos_right hq (poissonP_pos ha _).le).ne',
    log_poissonP ha, log_ensembleAt γ hb hx]
  ring

/-- The singleton cost is exactly its angle normalization. -/
theorem singleton_cost (hγ : 0 ≤ γ) : dysonCost 1 γ = γ * log (2 * π) := by
  have hn := (Gamma_pos_of_pos (show 0 < 1 + γ by linarith)).ne'
  simp [dysonCost, angleCost, div_self hn]

theorem branch_constant (m : ℕ) (hγ : 0 ≤ γ) :
    -threshold (m + 1) γ - log ((m + 1 : ℕ) : ℝ) - log (2 * π) + Sharp.D m γ +
      (1 - γ) * (((m : ℝ) + 1) * log (2 * π) - m * log m) =
      -dysonCost (m + 1) γ := by
  rw [threshold, singleton_cost hγ, Nat.add_sub_cancel, Sharp.D]
  unfold dysonCost
  ring

end Thermal.Stability.Rate
