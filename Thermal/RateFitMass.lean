/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateFitLaw

@[expose] public section

/-!
# Displacement from the full variation of equal-mass references
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {α a : ℂ}

theorem shifted_distance (hν : ν.real Set.univ = 2 * π) (hα : ‖α‖ < 1) (ha : ‖a‖ < 1)
    (N : ℝ) (hN : 0 ≤ N) :
    N * ‖pole α a‖ ≤ ∫ z, |N * poissonP α z - N * poissonP a z| ∂ν := by
  have hc : ∀ {b : ℂ}, ‖b‖ < 1 → Measurable (fun z => N * poissonP b z) :=
    fun {_} hb => measurable_const.mul (poissonP_continuous hb).measurable
  rw [← moved_distance ν hα (hc hα) (hc ha), poissonP_move hα hα, poissonP_move hα ha, pole_self]
  simp_rw [← mul_sub, abs_mul, abs_of_nonneg hN, integral_const_mul]
  have h := poissonP_distance hν (show ‖(0 : ℂ)‖ < 1 by simp) (pole_inside hα ha)
  rw [zero_sub, norm_neg] at h
  exact mul_le_mul_of_nonneg_left h hN

theorem shifted_distance_via (hν : ν.real Set.univ = 2 * π) (hα : ‖α‖ < 1) (ha : ‖a‖ < 1)
    (N : ℝ) (hN : 0 ≤ N) {u : Circle → ℝ} (hu : Integrable u ν) :
    N * ‖pole α a‖ ≤ (∫ z, |u z - N * poissonP α z| ∂ν) +
      ∫ z, |u z - N * poissonP a z| ∂ν := by
  refine (shifted_distance hν hα ha N hN).trans ?_
  have i := (poissonP_int (ν := ν) hα).const_mul N
  have j := (poissonP_int (ν := ν) ha).const_mul N
  refine le_trans ?_ (integral_add (hu.sub i).abs (hu.sub j).abs).le
  refine integral_mono (i.sub j).abs ((hu.sub i).abs.add (hu.sub j).abs) ?_
  intro z
  change |N * poissonP α z - N * poissonP a z| ≤
    |u z - N * poissonP α z| + |u z - N * poissonP a z|
  rw [abs_sub_comm (u z)]
  exact abs_sub_le _ _ _

end Thermal.Stability.Rate
