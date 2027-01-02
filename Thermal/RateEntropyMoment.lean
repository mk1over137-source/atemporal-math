/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEntropyIntegral

@[expose] public section

/-!
# Finite entropy from a bounded reference
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem raw_of_ratio {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {p q : X → ℝ} {B : ℝ} (hp : ∀ x, 0 ≤ p x) (hi : Integrable p μ)
    (hq : ∀ᵐ x ∂μ, 0 < q x) (hb : ∀ x, q x ≤ B)
    (hk : Integrable (fun x => p x * log (p x / q x)) μ) :
    Integrable (fun x => p x * log (p x)) μ := by
  have hm := hi.aemeasurable
  refine integrable_of_le_of_le (hm.mul hm.log).aestronglyMeasurable
    (ae_of_all _ fun x => ?_) ?_ (integrable_const (-1 : ℝ)) (hk.add (hi.mul_const (log B)))
  · linarith only [hp x, self_sub_one_le_mul_log (hp x)]
  filter_upwards [hq] with x hx
  change p x * log (p x) ≤ p x * log (p x / q x) + p x * log B
  rcases (hp x).eq_or_lt with h | h
  · simp [← h]
  rw [log_div h.ne' hx.ne', mul_sub]
  linarith only [mul_le_mul_of_nonneg_left (log_le_log hx (hb x)) h.le]

end Thermal.Stability.Rate
