/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSplitEstimate

@[expose] public section

/-!
# Integrating the label cost for subdensities

Apply the pointwise comparison before passing to either block.
This keeps the combinatorial charge for every label assignment.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ι X : Type*} [Fintype ι] [MeasurableSpace X] {μ : Measure X}

theorem merge_sectors [IsFiniteMeasure μ] {q : ι → X → ℝ}
    (hm : ∀ i, Measurable (q i)) (hn : ∀ i x, 0 ≤ q i x)
    (he : ∀ i, Integrable (fun x => q i x * log (q i x)) μ)
    (h₁ : (∫ x, ∑ i, q i x ∂μ) = 1) :
    let Q x := ∑ i, q i x
    BlockLaw μ Q ∧ ent μ Q ≤ (∑ i, ent μ (q i)) + log (Fintype.card ι) := by
  intro Q
  have hq : Measurable Q := Finset.measurable_fun_sum _ (fun i _ => hm i)
  have hp (x : X) : 0 ≤ Q x := Finset.sum_nonneg fun i _ => hn i x
  have hs := Integrable.of_integral_ne_zero (h₁.trans_ne one_ne_zero)
  have ht := integrable_finsetSum Finset.univ fun i _ => he i
  have hk := hs.mul_const (log (Fintype.card ι))
  have hl (x : X) : Q x * log (Q x) ≤
      (∑ i, q i x * log (q i x)) + Q x * log (Fintype.card ι) :=
    label_log_sum (a := fun i => q i x) fun i => hn i x
  have hu : Integrable (fun x => Q x * log (Q x)) μ := by
    refine integrable_of_le_of_le (hq.mul hq.log).aestronglyMeasurable ?_ (ae_of_all _ hl)
      (integrable_const (-1 : ℝ)) (ht.add hk)
    exact ae_of_all _ fun x => (by linarith only [hp x] :
      -1 ≤ Q x - 1).trans (self_sub_one_le_mul_log (hp x))
  refine ⟨⟨hq, hp, h₁, hu⟩, (integral_mono hu (ht.add hk) hl).trans_eq ?_⟩
  rw [integral_add' ht hk, integral_finsetSum _ (fun i _ => he i), integral_mul_const, h₁, one_mul]
  rfl
end Thermal.Stability.Rate
