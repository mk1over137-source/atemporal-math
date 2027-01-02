/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTrialBranch

@[expose] public section

/-!
# A labelled subdensity with controlled loss on disjoint core caps
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} {m : ℕ} {γ x δ : ℝ}
  {E : Set (Fin (m + 1) → Circle)}

/-- Keep only narrow cap configurations and the normalized chord factors. -/
def narrowBranch (hb : ‖-poleAt x‖ < 1) (γ δ : ℝ) (i : Fin (m + 1))
    (y : Fin (m + 1) → Circle) : ℝ :=
  joint i (poleAt x) hb γ y * narrowKept δ i y

private theorem narrowBranch_meas (hx : 0 ≤ x) (hb : ‖-poleAt x‖ < 1) (hγ : 0 ≤ γ)
    (δ : ℝ) (i : Fin (m + 1)) : Measurable (narrowBranch hb γ δ i) :=
  (joint_continuous i (poleAt_internal hx) hb hγ).measurable.mul
    ((coreFactor_continuous i).measurable.indicator (narrowCap_measurable δ i))

private theorem narrowBranch_nn (hx : 0 ≤ x) (hb : ‖-poleAt x‖ < 1) (γ δ : ℝ)
    (i : Fin (m + 1)) (y : Fin (m + 1) → Circle) : 0 ≤ narrowBranch hb γ δ i y :=
  mul_nonneg (joint_nonneg i (poleAt_internal hx) hb γ y)
    (indicator_nonneg (fun z _ => coreFactor_nonneg i z) y)

private theorem narrowBranch_int [IsFiniteMeasure ν] (hx : 0 ≤ x)
    (hb : ‖-poleAt x‖ < 1) (hγ : 0 ≤ γ) (δ : ℝ) (i : Fin (m + 1)) :
    Integrable (narrowBranch hb γ δ i) (configBase ν (m + 1)) :=
  compact_mul_int (joint_continuous i (poleAt_internal hx) hb hγ)
    (((coreFactor_continuous i).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator (narrowCap_measurable δ i))

private theorem narrowBranch_le (hx : 0 ≤ x) (hb : ‖-poleAt x‖ < 1) (γ : ℝ)
    (hδ : δ ≤ 1) (i : Fin (m + 1)) (y : Fin (m + 1) → Circle) :
    narrowBranch hb γ δ i y ≤ joint i (poleAt x) hb γ y :=
  mul_le_of_le_one_right (joint_nonneg i (poleAt_internal hx) hb γ y)
    ((narrowKept_le hδ i y).trans (kept_le_one i y))

private theorem narrowBranch_coeff (hx : 0 ≤ x) (hb : ‖-poleAt x‖ < 1)
    (γ : ℝ) (hδ : δ ≤ 1) (i : Fin (m + 1)) (y : Fin (m + 1) → Circle) :
    narrowBranch hb γ δ i y / ((m + 1 : ℕ) : ℝ) ≤
      exp (threshold (m + 1) γ) * coreBranch i (poleAt_internal hx) γ y := by
  rw [coreBranch, branchCoeff, ← mul_assoc, ← mul_assoc, ← mul_div_assoc, exp_neg,
    mul_inv_cancel₀ (exp_pos _).ne', one_div, inv_mul_eq_div, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (narrowKept_le hδ i y)
    (joint_nonneg i (poleAt_internal hx) hb γ y)) (Nat.cast_nonneg _)

variable [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
include hν

private theorem narrowCore_lower (m : ℕ) (hx : 0 ≤ x)
    (hb : ‖-poleAt x‖ < 1) (hγ : 0 ≤ γ) (hg : γ ≤ 1) (hδ : δ ≤ 1) :
    mixture (narrowBranch hb γ δ) ≤ᵐ[configBase ν (m + 1)]
      balancedW ν m γ x (balancedPool m x) := by
  filter_upwards [coreSum_weight hν m (poleAt_internal hx) hγ hg] with y hy
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hy (exp_pos (threshold (m + 1) γ)).le)
  rw [mixture, coreSum, Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => narrowBranch_coeff hx hb γ hδ i y

private theorem narrowCore_project (m : ℕ) (hx : 0 ≤ x)
    (hb : ‖-poleAt x‖ < 1) (hγ : 0 ≤ γ) (hδ : δ ≤ 1) :
    intensity ν (mixture (narrowBranch (m := m) hb γ δ)) ≤ law ν (balancedPool m x) := by
  have ha := poleAt_internal hx
  have hj := mixture_intensity (Nat.succ_pos m)
    (fun i => (joint_continuous i ha hb hγ).measurable)
    (fun i => joint_nonneg i ha hb γ) (fun i => joint_intensity hν i ha hb hγ)
  refine le_trans (intensity_mono ?_) hj.le
  exact ae_of_all _ fun y => div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ => narrowBranch_le hx hb γ hδ i y) (Nat.cast_nonneg _)

theorem narrowCore_exists (hx : 0 ≤ x) (hw : width x ≤ 1 / 2)
    (hγ : 0 ≤ γ) (hg : γ ≤ 1) (hδ : δ ≤ 1)
    (hE : ∀ i y, y ∈ narrowCap δ i → y ∉ E) :
    ∃ B, TrialCore ν m γ x (coreSlack ν m x δ) E B := by
  have hb : ‖-poleAt x‖ < 1 := by rw [norm_neg]; exact poleAt_internal hx
  have hi := narrowBranch_int (ν := ν) (m := m) hx hb hγ δ
  refine ⟨mixture (narrowBranch hb γ δ), ?_, mixture_nonneg (narrowBranch_nn hx hb γ δ),
    mixture_integrable hi, ?_, ?_, narrowCore_lower hν m hx hb hγ hg hδ,
    narrowCore_project hν m hx hb hγ hδ⟩
  · exact (Finset.measurable_fun_sum _ fun i _ =>
      narrowBranch_meas hx hb hγ δ i).div_const _
  · rw [integral_mixture hi, le_div_iff₀ (by positivity : 0 < ((m + 1 : ℕ) : ℝ))]
    have h := Finset.sum_le_sum (s := Finset.univ)
      fun i _ => narrowKept_mean hν hx hw hb hγ hδ (m := m) i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] at h
    exact h
  · intro y hy
    rw [mixture, Finset.sum_eq_zero, zero_div]
    intro i _
    have ho : y ∉ narrowCap δ i := fun h => hE i y h hy
    rw [narrowBranch, narrowKept, indicator_of_notMem ho, mul_zero]

end Thermal.Stability.Rate.Leading
