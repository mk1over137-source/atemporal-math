/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateBranches

@[expose] public section

/-!
# Mass of the full disjoint core

At a real parameter r close to one this loses at most a constant
times 1-r, with the exact leading coefficient exp(-threshold).
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Set

variable {m : ℕ} {a : ℂ} {γ : ℝ} {ν : Measure Circle}

theorem branchCoeff_total (m : ℕ) (γ : ℝ) :
    ((m + 1 : ℕ) : ℝ) * branchCoeff m γ = exp (-threshold (m + 1) γ) := by
  rw [branchCoeff, mul_div_cancel₀ _ (by positivity)]

theorem coreBranch_integral (ν : Measure Circle) (i : Fin (m + 1)) (ha : ‖a‖ < 1) (hγ : 0 ≤ γ) :
    (∫ x, coreBranch i ha γ x ∂Measure.pi (fun _ => ν)) =
      branchCoeff m γ * ∫ x, kept i x
        ∂law (Measure.pi (fun _ => ν)) (joint i a (b := -a) (by rwa [norm_neg]) γ) := by
  have hb : ‖-a‖ < 1 := by rwa [norm_neg]
  rw [integral_law _ (joint_continuous i ha hb hγ).measurable (joint_nonneg i ha hb γ)]
  unfold coreBranch
  simp_rw [smul_eq_mul, mul_assoc, integral_const_mul]

variable [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
include hν

theorem coreBranch_bounds (i : Fin (m + 1)) (ha : ‖a‖ < 1) (hγ : 0 ≤ γ) :
    let A := ∫ x, coreBranch i ha γ x ∂Measure.pi (fun _ => ν)
    branchCoeff m γ * (1 - (2 * (m + 1 : ℝ) + m) * (1 - a.re)) ≤ A ∧
      A ≤ branchCoeff m γ := by
  obtain ⟨hl, hu⟩ := kept_mean hν i ha hγ
  have hp := (branchCoeff_pos m γ).le
  dsimp only
  rw [coreBranch_integral ν i ha hγ]
  exact ⟨mul_le_mul_of_nonneg_left hl hp, mul_le_of_le_one_right hp hu⟩

theorem coreSum_mass (m : ℕ) (ha : ‖a‖ < 1) (hγ : 0 ≤ γ) :
    let A := ∫ x, coreSum m ha γ x ∂Measure.pi (fun _ => ν)
    exp (-threshold (m + 1) γ) * (1 - (2 * (m + 1 : ℝ) + m) * (1 - a.re)) ≤ A ∧
      A ≤ exp (-threshold (m + 1) γ) := by
  dsimp only
  rw [coreSum_integral m ha hγ]
  have aux (t : ℝ) : (∑ _ : Fin (m + 1), branchCoeff m γ * t) =
      exp (-threshold (m + 1) γ) * t := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      branchCoeff_total]
  constructor
  · rw [← aux]
    exact Finset.sum_le_sum fun i _ => (coreBranch_bounds hν i ha hγ).1
  · have h := aux 1
    simp only [mul_one] at h
    rw [← h]
    exact Finset.sum_le_sum fun i _ => (coreBranch_bounds hν i ha hγ).2

end Thermal.Stability.Rate
