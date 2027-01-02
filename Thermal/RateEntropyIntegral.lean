/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEntropyMass

@[expose] public section

/-!
# A logarithmic interaction from an inverse half power test
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem distance_test_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p d : X → ℝ} (hp : ∀ x, 0 ≤ p x) (hi : Integrable p μ) (hm : Measurable d)
    (hd : ∀ x, 0 ≤ d x) (hb : ∀ x, d x ≤ 2)
    (ht : Integrable (fun x => p x * log (1 + d x ^ (-(1 / 2 : ℝ)))) μ) :
    Integrable (fun x => p x * (-log (d x))) μ := by
  refine integrable_of_le_of_le (hi.aestronglyMeasurable.mul hm.log.neg.aestronglyMeasurable)
    (ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_) (hi.mul_const (-log 2))
    (ht.mul_const 2)
  · apply mul_le_mul_of_nonneg_left _ (hp x)
    apply neg_le_neg
    rcases (hd x).eq_or_lt with hx | hx
    · rw [← hx, log_zero]
      exact log_nonneg (by norm_num)
    exact log_le_log hx (hb x)
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hp x)
    rcases (hd x).eq_or_lt with hx | hx
    · rw [← hx, log_zero, neg_zero]
      exact mul_nonneg (log_nonneg (le_add_of_nonneg_right
        (rpow_nonneg le_rfl _))) zero_le_two
    have h := log_le_log (rpow_pos_of_pos hx (-(1 / 2 : ℝ)))
      (le_add_of_nonneg_left zero_le_one)
    rw [log_rpow hx] at h
    linarith only [h]

end Thermal.Stability.Rate
