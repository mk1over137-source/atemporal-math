/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateBalanceLimit

@[expose] public section

/-!
# The tails on the wrong side of the selected cut
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem spill_side {a b r s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 3 / 4 ≤ s) : b ≤ 2 * (r ^ 2 * a + s ^ 2 * b) := by
  have hl : 1 ≤ 2 * s ^ 2 := by nlinarith only [hs]
  linarith only [mul_le_mul_of_nonneg_right hl hb, mul_nonneg (sq_nonneg r) ha]

theorem spill_pair {t : ℝ} (ht : 3 / 4 ≤ t) (ht' : t ≤ 5 / 4)
    (z : Circle) {f g : ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) (u : Circle → ℝ) :
    let I := Metric.ball (1 : Circle) t
    let B := |u z - (f + g)| + 2 * (dist z 1 ^ 2 * f + dist z (-1) ^ 2 * g)
    |I.indicator u z - f| ≤ B ∧ |Iᶜ.indicator u z - g| ≤ B := by
  dsimp only
  by_cases h : z ∈ Metric.ball (1 : Circle) t
  · rw [Set.indicator_of_mem h, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h),
      zero_sub, abs_neg, abs_of_nonneg hg]
    have hi := dist_triangle (1 : Circle) z (-1)
    rw [opposite_distance, dist_comm 1 z] at hi
    have hs : 3 / 4 ≤ dist z (-1) := by linarith only [hi, ht', Metric.mem_ball.mp h]
    have hl := spill_side (r := dist z 1) hf hg hs
    have he := abs_sub_le (u z) (f + g) f
    rw [add_sub_cancel_left, abs_of_nonneg hg] at he
    exact ⟨he.trans (by gcongr), hl.trans (le_add_of_nonneg_left (abs_nonneg _))⟩
  · rw [Set.indicator_of_notMem h, Set.indicator_of_mem (Set.mem_compl h),
      zero_sub, abs_neg, abs_of_nonneg hf]
    have hs := ht.trans (le_of_not_gt (mt Metric.mem_ball.mpr h))
    have hl := spill_side (r := dist z (-1)) hg hf hs
    rw [add_comm (dist z (-1) ^ 2 * g)] at hl
    have he := abs_sub_le (u z) (f + g) g
    rw [add_sub_cancel_right, abs_of_nonneg hf] at he
    exact ⟨hl.trans (le_add_of_nonneg_left (abs_nonneg _)), he.trans (by gcongr)⟩
end Thermal.Stability.Rate
