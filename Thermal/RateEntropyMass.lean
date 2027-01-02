/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateDefectModel

@[expose] public section

/-!
# Testing entropy against a logarithm
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem log_test_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {p u : X → ℝ} (hp : ∀ x, 0 ≤ p x) (hm : Measurable p)
    (he : Integrable (fun x => p x * log (p x)) μ) (hu : ∀ x, 0 ≤ u x)
    (hi : Integrable u μ) : Integrable (fun x => p x * log (1 + u x)) μ := by
  have hbase : Integrable (fun x => 1 + u x) μ := (integrable_const (1 : ℝ)).add hi
  refine (he.add hbase).mono'
    (hm.aemeasurable.mul hbase.aemeasurable.log).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have hb : 1 ≤ 1 + u x := le_add_of_nonneg_right (hu x)
  have hb' := zero_lt_one.trans_le hb
  change ‖p x * log (1 + u x)‖ ≤ p x * log (p x) + (1 + u x)
  rw [Real.norm_of_nonneg (mul_nonneg (hp x) (log_nonneg hb))]
  rcases (hp x).eq_or_lt with hx | hx
  · simpa only [← hx, zero_mul, zero_add] using hb'.le
  have h := log_le_sub_one_of_pos (div_pos hb' hx)
  rw [log_div hb'.ne' hx.ne'] at h
  have h' := mul_le_mul_of_nonneg_right h hx.le
  rw [sub_mul _ 1, div_mul_cancel₀ _ hx.ne', one_mul] at h'
  linarith only [h', hx]

end Thermal.Stability.Rate
