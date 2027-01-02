/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateAngularMass

@[expose] public section

/-!
# Cost of a transformed annulus
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Cutoff

variable {ν : Measure Circle} {ρ v : Circle → ℝ} {x : Circle}
  {α R : ℝ} {T : Circle → Circle}

theorem mapsCaps.cost (h : mapsCaps x α R T) (ha : 0 < α) (hb : α ≤ 1 / 8) (hr : 0 < R)
    (hn : ∀ z, 0 ≤ ρ z) (z : Circle) :
    ρ z * axisCost (T z) ≤ 16 * α ^ 2 * ρ z + 4 *
      ((if dist x z < R then ρ z else 0) - (if dist x z < α ^ 2 * R then ρ z else 0)) := by
  by_cases hi : dist x z < α ^ 2 * R
  · have he : α ^ 2 * R ≤ R := mul_le_of_le_one_left hr.le
      (pow_le_one₀ ha.le (by linarith))
    rw [ite_eq_left (hi.trans_le he), ite_eq_left hi, sub_self, mul_zero, add_zero, mul_comm (ρ z)]
    refine mul_le_mul_of_nonneg_right ((min_le_right _ _).trans ?_) (hn z)
    linarith only [pow_le_pow_left₀ dist_nonneg ((h z).1 hi) 2, sq_nonneg α]
  rw [ite_eq_right hi]
  by_cases ho : dist x z < R
  · rw [ite_eq_left ho, sub_zero]
    linarith only [mul_le_mul_of_nonneg_left (axisCost_le (T z)) (hn z),
      mul_nonneg (sq_nonneg α) (hn z)]
  rw [ite_eq_right ho, sub_self, mul_zero, add_zero, mul_comm (ρ z)]
  refine mul_le_mul_of_nonneg_right ((min_le_left _ _).trans ?_) (hn z)
  linarith only [pow_le_pow_left₀ dist_nonneg ((h z).2 (le_of_not_gt ho)) 2]

theorem mapsCaps.moment (h : mapsCaps x α R T) (ha : 0 < α) (hb : α ≤ 1 / 8)
    (hr : 0 < R) (hm : Measurable T) (hi : Integrable ρ ν) (hn : ∀ z, 0 ≤ ρ z)
    (he : ∀ f : Circle → ℝ, Measurable f →
      (∫ z, v z * f z ∂ν) = ∫ z, ρ z * f (T z) ∂ν) :
    axisMoment ν v ≤ 16 * α ^ 2 * (∫ z, ρ z ∂ν) + 4 *
      (localMass ν ρ R x - localMass ν ρ (α ^ 2 * R) x) := by
  have hk : Integrable (fun z => ρ z * axisCost (T z)) ν := by
    refine hi.mul_bdd (axisCost_continuous.measurable.comp hm).aestronglyMeasurable
      (c := 4) (ae_of_all _ fun z => ?_)
    exact (Real.norm_of_nonneg (axisCost_nonneg (T z))).trans_le (axisCost_le _)
  have h₁ := local_integrable hi R x
  have h₂ := local_integrable hi (α ^ 2 * R) x
  have hl := integral_mono hk ((hi.const_mul (16 * α ^ 2)).add ((h₁.sub h₂).const_mul 4))
    (h.cost ha hb hr hn)
  unfold axisMoment localMass
  simp_rw [mul_comm (axisCost _)]
  rw [he _ axisCost_continuous.measurable, ← integral_sub h₁ h₂, ← integral_const_mul,
    ← integral_const_mul]
  exact hl.trans_eq (integral_add (hi.const_mul (16 * α ^ 2)) ((h₁.sub h₂).const_mul 4))
end Thermal.Stability.Rate
