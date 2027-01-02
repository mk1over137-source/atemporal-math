/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingBeltTensor

@[expose] public section

/-!
# Comparison with the exact one-label projection

The extra factor m+1 removes the labelled branch coefficient. Integrate
the absolute error under a dominating product, keeping the main marked
integral under the exact branch law.
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading.Belt

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {x γ δ K L ε : ℝ}
  {s e : Circle → ℝ} {i l : Fin (m + 1)}

private theorem branch_mark_int (hx : 0 ≤ x) (hγ : 0 ≤ γ)
    (hK : ∀ y, branch i hx γ y ≤ K * ∏ j, base i j x (y j)) (l : Fin (m + 1))
    {M : Circle → ℝ} (hM : Measurable M) (hp : ∀ z, 0 ≤ M z)
    (hi : Integrable (fun z => base i l x z * M z) ν) :
    Integrable (fun y => branch i hx γ y * M (y l)) (configBase ν (m + 1)) := by
  have hc : Continuous (branch i hx γ) :=
    joint_continuous i (poleAt_internal hx) (opposite_inside hx) hγ
  have ht := tensor_int i l hx hi (e := 0) (integrable_zero _ _ _)
  refine (ht.const_mul K).mono'
    ((hc.measurable.mul (hM.comp (measurable_pi_apply l))).aestronglyMeasurable)
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (branch_nonneg i hx γ y) (hp _)), tensor_base i l hx,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hK y) (hp _)

private theorem tensor_point (hx : 0 ≤ x)
    (hK : ∀ y, branch i hx γ y ≤ K * ∏ j, base i j x (y j))
    {M : Circle → ℝ} (hp : ∀ z, 0 ≤ M z) (hzero : ∀ z ∉ beltG δ, M z = 0)
    {y : Fin (m + 1) → Circle} {b : ℝ}
    (h : y l ∈ beltG δ → |b - 1| ≤ ε + L * (expansion i l x e y - 1)) :
    |branch i hx γ y * M (y l) * b - branch i hx γ y * M (y l)| ≤
      K * (ε * tensor i l x M 0 y + L * (tensor i l x M e y - tensor i l x M 0 y)) := by
  rw [tensor_base i l hx, tensor_split i l hx]
  by_cases hy : y l ∈ beltG δ
  · have hd := mul_le_mul_of_nonneg_right (hK y) (hp (y l))
    have hj := mul_nonneg (branch_nonneg i hx γ y) (hp (y l))
    rw [← mul_sub_one, abs_mul, abs_of_nonneg hj]
    refine (mul_le_mul hd (h hy) (abs_nonneg _) (hj.trans hd)).trans_eq ?_
    ring
  simp [hzero _ hy]

/-- Product estimate with the single-belt reference integral left explicit. -/
theorem marked_bound (hν : ν.real univ = 2 * π) (hm : 0 < m)
    (hx : 0 ≤ x) (hγ : 0 ≤ γ) (hg : γ < 1)
    (hM : Measurable s) (hs : ∀ z, 0 ≤ s z) (hi : Integrable s ν)
    (hK : ∀ y, branch i hx γ y ≤ K * ∏ j, base i j x (y j))
    (he : Integrable e ν)
    (h : ∀ y : Fin (m + 1) → Circle, y l ∈ beltG δ →
      |bulk i l γ x δ s y - 1| ≤ ε + L * (expansion i l x e y - 1)) :
    |((m + 1 : ℕ) : ℝ) *
        (∫ y in marked i l δ, balancedW ν m γ x s y ∂configBase ν (m + 1)) -
      oneMass ν i l γ x δ s| ≤
      K * (ε + L * ((1 + ∫ z, e z ∂ν) ^ m - 1)) * oneMass ν i l γ x δ s := by
  have h₁ := (balancedW_int ν m hx hγ hg.le hM hs hi).const_mul ((m + 1 : ℕ) : ℝ)
  have h₂ := mark_int i l hm hx hγ hg.le hM hs hi δ
  have hp := mark_nonneg i l hm hx hs γ δ
  have h₃ := branch_mark_int hx hγ hK l (mark_meas i l hx hM γ δ) hp h₂
  have hS := marked_meas i l δ
  conv_lhs =>
    rw [← integral_const_mul, ← integral_indicator hS, ← branch_integral hν i l hx hγ hM δ]
  unfold oneMass
  refine tensor_bound hν i l hx h₂ he (h₁.indicator hS) h₃ K L ε ?_
  let _ := Weighted.haar_nullSingleton ν
  filter_upwards [distinct_ae ν] with y hy
  rw [bulk_identity hν i l hx hγ hg hs δ hy]
  exact tensor_point hx hK hp (fun _ hz => indicator_of_notMem hz _) (h y)

end Thermal.Stability.Rate.Leading.Belt
