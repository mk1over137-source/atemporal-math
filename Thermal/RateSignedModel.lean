/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSignedLimit

@[expose] public section

/-!
# Finite sets with large odd harmonic weight
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem odd_weight (L : ℝ) :
    ∃ s : Finset ℕ, (∀ k ∈ s, Odd (k + 1)) ∧
      L < ∑ k ∈ s, 1 / ((k : ℝ) + 1) := by
  obtain ⟨N, hN⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_gt_atTop (2 * L))).exists
  refine ⟨(Finset.range N).image (fun j => 2 * j), ?_, ?_⟩
  · intro k hk
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hk
    exact ⟨j, rfl⟩
  rw [Finset.sum_image (by intro i _ j _ hij; dsimp only at hij; omega)]
  have ht : (∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 1)) ≤
      2 * ∑ j ∈ Finset.range N, 1 / (((2 * j : ℕ) : ℝ) + 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    push_cast
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  linarith only [hN, ht]
end Thermal.Stability.Rate
