/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSplitBound

@[expose] public section

/-!
# Entropy cost of forgetting a finite label

The reference weights are equal. The label masses need not be
equal or strictly positive.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ι : Type*} [Fintype ι]

theorem label_log_sum {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    (∑ i, a i) * log (∑ i, a i) ≤
      (∑ i, a i * log (a i)) + (∑ i, a i) * log (Fintype.card ι) := by
  cases isEmpty_or_nonempty ι
  · simp
  have hn : 0 < (Fintype.card ι : ℝ) := by positivity
  rcases (Finset.sum_nonneg (s := Finset.univ) fun i _ => ha i).eq_or_lt with hh | hp
  · have hz (i : ι) : a i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => ha i)).mp hh.symm i (Finset.mem_univ _)
    simp [hz]
  let t := (∑ i, a i) / Fintype.card ι
  have h (i : ι) : a i * log t + a i - t ≤ a i * log (a i) := by
    simpa using linear_entropy (ha i) one_pos (show 0 < t from div_pos hp hn)
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at ht
  unfold t at ht
  rw [mul_div_cancel₀ _ hn.ne', log_div hp.ne' hn.ne'] at ht
  linarith only [ht]
end Thermal.Stability.Rate
