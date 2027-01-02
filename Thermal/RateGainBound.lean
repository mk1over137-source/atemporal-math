/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateLogRatio

@[expose] public section

/-!
# Integrating the branch comparison

The label normalization contributes log of the count. The mixture
estimate will remove precisely that term up to an error of smaller order.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {m : ℕ} {a b : ℂ} {γ d : ℝ} {ν : Measure Circle} [ν.IsHaarMeasure]
  (hν : ν.real Set.univ = 2 * π)

include hν

theorem joint_deficit_gain (i : Fin (m + 1)) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (hγ : 0 ≤ γ) (hg : γ ≤ 1) :
    deficit ν γ (joint i a hb γ) (pool m a b) ≤ threshold (m + 1) γ + log (m + 1 : ℕ) -
      (1 - γ) * ∫ x, joint i a hb γ x * poolGain m a b (x i) ∂Measure.pi (fun _ => ν) := by
  let μ := Measure.pi fun _ : Fin (m + 1) => ν
  let Q := joint i a hb γ
  let A := threshold (m + 1) γ + log (m + 1 : ℕ)
  have d := joint_data hν i ha hb hγ
  have hQ : Integrable Q μ := Integrable.of_integral_ne_zero (d.h1.trans_ne one_ne_zero)
  have hc := joint_cross_log_int (ν := ν) i ha hb hγ γ
  have hg' := gain_integrable (ν := ν) i ha hb hγ
  have h₁ : Integrable (fun x => Q x * A - Q x * log (crossProduct i a b γ x)) μ :=
    (hQ.mul_const A).sub hc
  have h₂ := hg'.const_mul (1 - γ)
  obtain ⟨hi, he⟩ := own_weight (Nat.succ_pos m) γ d
  rw [← he]
  have hr : Integrable (fun x => Q x * A - Q x * log (crossProduct i a b γ x) -
      (1 - γ) * (Q x * poolGain m a b (x i))) μ := h₁.sub h₂
  refine (integral_mono_ae hi hr ?_).trans_eq ?_
  · let _ := Weighted.haar_nullSingleton ν
    filter_upwards [distinct_ae (n := m + 1) ν] with x hx
    have h := mul_le_mul_of_nonneg_left (log_branch_bound hν i ha hb hγ hg hx) (d.hp x)
    simp only [mul_sub, mul_left_comm (joint i a hb γ x) (1 - γ)] at h
    exact h
  rw [integral_sub h₁ h₂, integral_sub (hQ.mul_const A) hc, integral_mul_const,
    integral_const_mul]
  unfold Q μ
  rw [d.h1, one_mul, joint_cross_log_zero hν i ha hb hγ γ, sub_zero]

theorem joint_deficit_linear (hm : 1 ≤ m) (i : Fin (m + 1)) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (hd : 0 < d) (hu : d ≤ 1) (hb : ‖south d‖ < 1) :
    deficit ν γ (joint i (-south d) hb γ) (pool m (-south d) (south d)) ≤
      threshold (m + 1) γ + log (m + 1 : ℕ) - (1 - γ) * (d / 8) := by
  have ha : ‖-south d‖ < 1 := by rwa [norm_neg]
  exact (joint_deficit_gain hν i ha hb hγ hg).trans
    (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (joint_gain hν hm i hγ hd hu hb)
      (sub_nonneg.mpr hg)))

end Thermal.Stability.Rate
