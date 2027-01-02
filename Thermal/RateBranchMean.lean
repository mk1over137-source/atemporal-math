/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateExpected

@[expose] public section

/-!
# The mean cross interaction on an unrestricted branch

The power parameter in the cross product can differ from the
interaction parameter in the group.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {m : ℕ} {a b : ℂ} {γ : ℝ} {ν : Measure Circle} [ν.IsHaarMeasure]

theorem cross_log_expand (ν : Measure Circle) [ν.IsHaarMeasure] (i : Fin (m + 1))
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (γ η : ℝ) :
    (fun x => joint i a hb γ x * log (crossProduct i a b η x)) =ᵐ[Measure.pi fun _ => ν]
      fun x => 2 * η * ∑ j, joint i a hb γ x * log (crossFactor a b (x i) (others i x j)) := by
  let _ := Weighted.haar_nullSingleton ν
  filter_upwards [distinct_ae (n := m + 1) ν] with x hx
  simp only [crossProduct_log ha hb i η hx, ← Finset.mul_sum, mul_left_comm]

theorem joint_cross_log_int (i : Fin (m + 1))
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hγ : 0 ≤ γ) (η : ℝ) :
    Integrable (fun x => joint i a hb γ x * log (crossProduct i a b η x))
      (Measure.pi fun _ => ν) := by
  have h := integrable_finsetSum Finset.univ (fun j _ => joint_cross_int (ν := ν) i j ha hb hγ)
  exact (h.const_mul _).congr (cross_log_expand ν i ha hb γ η).symm

theorem joint_cross_log_zero (hν : ν.real Set.univ = 2 * π) (i : Fin (m + 1))
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hγ : 0 ≤ γ) (η : ℝ) :
    (∫ x, joint i a hb γ x * log (crossProduct i a b η x)
      ∂Measure.pi (fun _ => ν)) = 0 := by
  rw [integral_congr_ae (cross_log_expand ν i ha hb γ η), integral_const_mul,
    integral_finsetSum _ (fun j _ => joint_cross_int i j ha hb hγ)]
  simp only [fun j => joint_cross_mean hν i j ha hb hγ, Finset.sum_const_zero, mul_zero]

end Thermal.Stability.Rate
