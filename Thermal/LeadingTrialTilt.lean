/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTrialBudget

@[expose] public section

/-!
# The aperture-dependent test intensity in the supercritical regime
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} {m : ℕ} {γ x δ : ℝ}

theorem trialBelt_meas (m : ℕ) (δ : ℝ) : MeasurableSet (beltE m δ) := by
  apply MeasurableSet.union
  · apply MeasurableSet.iUnion
    intro i
    rw [beltA, ofPred_and, ofPred_forall]
    apply MeasurableSet.inter ((measurable_beltG δ).preimage (measurable_pi_apply i))
    exact MeasurableSet.iInter fun j => measurableSet_ball.preimage (measurable_pi_apply _)
  apply MeasurableSet.iUnion
  intro i
  apply MeasurableSet.iUnion
  intro j
  rw [beltC, ofPred_and, ofPred_and, ofPred_forall]
  apply MeasurableSet.inter (measurableSet_ball.preimage (measurable_pi_apply i))
  apply MeasurableSet.inter ((measurable_beltG δ).preimage (measurable_pi_apply (i.succAbove j)))
  apply MeasurableSet.iInter
  intro k
  by_cases h : k = j
  · simp [h]
  simp only [h, ne_eq, not_false_eq_true, true_implies]
  exact measurableSet_ball.preimage (measurable_pi_apply _)

private theorem power_sandwich {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hγ : 1 / 2 ≤ γ) (hg : γ ≤ 1) :
    A + B ≤ (A ^ γ + B ^ γ) ^ γ⁻¹ ∧ (A ^ γ + B ^ γ) ^ γ⁻¹ ≤ 4 * (A + B) := by
  have h := one_half_pos.trans_le hγ
  have ht := add_nonneg hA hB
  have he : A ^ γ + B ^ γ ≤ 2 * (A + B) ^ γ := by
    rw [two_mul]
    exact add_le_add (rpow_le_rpow hA (le_add_of_nonneg_right hB) h.le)
      (rpow_le_rpow hB (le_add_of_nonneg_left hA) h.le)
  constructor
  · have hl := rpow_le_rpow (rpow_nonneg ht γ) (rpow_add_le_add_rpow hA hB h.le hg)
      (inv_nonneg.mpr h.le)
    rwa [rpow_rpow_inv ht h.ne'] at hl
  have hu := rpow_le_rpow (add_nonneg (rpow_nonneg hA γ) (rpow_nonneg hB γ)) he
    (inv_nonneg.mpr h.le)
  rw [Real.mul_rpow two_pos.le (rpow_nonneg ht γ), rpow_rpow_inv ht h.ne'] at hu
  refine hu.trans (mul_le_mul_of_nonneg_right ?_ ht)
  have hz : γ⁻¹ ≤ 2 := (inv_le_comm₀ h two_pos).mpr (by rwa [← one_div])
  have hk := rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) hz
  norm_num [rpow_two] at hk
  exact hk

private theorem trialTilt_sandwich (m : ℕ) (hx : 0 ≤ x)
    (hγ : 1 / 2 ≤ γ) (hg : γ ≤ 1) (z : Circle) :
    balancedPool m x z ≤ beltS m γ x z ∧ beltS m γ x z ≤ 4 * balancedPool m x z := by
  have hb : ‖-poleAt x‖ < 1 := by rw [norm_neg]; exact poleAt_internal hx
  rw [balancedPool, pool_eq]
  exact power_sandwich (poissonP_pos (poleAt_internal hx) z).le
    (mul_nonneg (Nat.cast_nonneg _) (poissonP_pos hb z).le) hγ hg

open scoped Classical

/-- Use the unaltered pool in the caps and the full power optimizer on the belt. -/
def trialTilt (m : ℕ) (γ x δ : ℝ) : Circle → ℝ :=
  (beltG δ).piecewise (beltS m γ x) (balancedPool m x)

private theorem trialTilt_upper (m : ℕ) (hx : 0 ≤ x) (hγ : 1 / 2 ≤ γ) (hg : γ ≤ 1)
    (δ : ℝ) (z : Circle) : trialTilt m γ x δ z ≤ 4 * balancedPool m x z := by
  by_cases hz : z ∈ beltG δ
  · rw [trialTilt, piecewise_eq_of_mem _ _ _ hz]
    exact (trialTilt_sandwich m hx hγ hg z).2
  rw [trialTilt, piecewise_eq_of_notMem _ _ _ hz]
  exact le_mul_of_one_le_left (balancedPool_pos m hx z).le (by norm_num)

theorem trialTilt_bounds (m : ℕ) (hx : 0 ≤ x) (hγ : 1 / 2 ≤ γ) (hg : γ ≤ 1) (δ : ℝ) :
    tiltBounds (balancedPool m x) (trialTilt m γ x δ) := by
  have ha := (poissonP_continuous (poleAt_internal hx)).measurable
  have hb := (poissonP_continuous (a := -poleAt x) (by rw [norm_neg]; exact poleAt_internal hx))
    |>.measurable
  have hs : Measurable (beltS m γ x) :=
    ((ha.pow measurable_const).add ((measurable_const.mul hb).pow measurable_const)).pow
      measurable_const
  refine ⟨hs.piecewise (measurable_beltG δ) (balancedPool_continuous m hx).measurable,
    ?_, 4, by norm_num, ?_⟩
  · intro z
    by_cases hz : z ∈ beltG δ
    · rw [trialTilt, piecewise_eq_of_mem _ _ _ hz]
      exact (trialTilt_sandwich m hx hγ hg z).1
    rw [trialTilt, piecewise_eq_of_notMem _ _ _ hz]
  exact trialTilt_upper m hx hγ hg δ

/-- Unnormalized extra mass of the power optimizer above the common pool. -/
def trialIncrease (ν : Measure Circle) (m : ℕ) (γ x δ : ℝ) : ℝ :=
  ∫ z in beltG δ, beltS m γ x z - balancedPool m x z ∂ν

theorem trialIncrease_eq (ν : Measure Circle) (m : ℕ) (γ x δ : ℝ) :
    trialIncrease ν m γ x δ =
      ∫ z, trialTilt m γ x δ z - balancedPool m x z ∂ν := by
  rw [trialIncrease, ← integral_indicator (measurable_beltG δ)]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    dsimp only
    by_cases hz : z ∈ beltG δ
    · rw [indicator_of_mem hz, trialTilt, piecewise_eq_of_mem _ _ _ hz]
    rw [indicator_of_notMem hz, trialTilt, piecewise_eq_of_notMem _ _ _ hz, sub_self]

theorem trialTilt_beltMass (ν : Measure Circle) (m : ℕ) (hx : 0 ≤ x)
    (hγ : 1 / 2 ≤ γ) (hg : γ ≤ 1) (δ : ℝ) :
    beltMass ν m γ x δ (trialTilt m γ x δ) = ∫ z in beltG δ, trialTilt m γ x δ z ∂ν := by
  have h := one_half_pos.trans_le hγ
  have hb : ‖-poleAt x‖ < 1 := by rw [norm_neg]; exact poleAt_internal hx
  apply setIntegral_congr_fun (measurable_beltG δ)
  intro z hz
  dsimp only
  have hp := (balancedPool_pos m hx z).trans_le (trialTilt_sandwich m hx hγ hg z).1
  have hn : 0 ≤ balancedA x z ^ γ + balancedC m x z ^ γ :=
    add_nonneg (rpow_nonneg (poissonP_pos (poleAt_internal hx) z).le _)
      (rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) (poissonP_pos hb z).le) _)
  have he : beltS m γ x z ^ γ = balancedA x z ^ γ + balancedC m x z ^ γ :=
    rpow_inv_rpow hn h.ne'
  rw [trialTilt, piecewise_eq_of_mem _ _ _ hz, ← he, ← rpow_add hp, add_sub_cancel,
    rpow_one]

variable [IsFiniteMeasure ν]

theorem trialTilt_int (m : ℕ) (hx : 0 ≤ x) (hγ : 1 / 2 ≤ γ) (hg : γ ≤ 1) (δ : ℝ) :
    Integrable (trialTilt m γ x δ) ν :=
  (trialTilt_bounds m hx hγ hg δ).integrable
    (profile_continuous ν (balancedPool_continuous m hx) fun z => (balancedPool_pos m hx z).le)

theorem trialTilt_belt (m : ℕ) (hx : 0 ≤ x) (hγ : 1 / 2 ≤ γ) (hg : γ ≤ 1) (δ : ℝ) :
    (∫ z in beltG δ, trialTilt m γ x δ z ∂ν) =
      beltPool ν m x δ + trialIncrease ν m γ x δ := by
  have h : trialIncrease ν m γ x δ =
      ∫ z in beltG δ, trialTilt m γ x δ z - balancedPool m x z ∂ν := by
    apply setIntegral_congr_fun (measurable_beltG δ)
    intro z hz
    dsimp only
    rw [trialTilt, piecewise_eq_of_mem _ _ _ hz]
  have hu := (balancedPool_continuous m hx).integrable_of_hasCompactSupport
    (μ := ν) (HasCompactSupport.of_compactSpace _)
  rw [h, integral_sub (trialTilt_int m hx hγ hg δ).integrableOn hu.integrableOn,
    beltPool, add_sub_cancel]

theorem trialTilt_belt_bound (m : ℕ) (hx : 0 ≤ x) (hw : width x ≤ 1 / 2)
    (hγ : 1 / 2 ≤ γ) (hg : γ ≤ 1) (hδ : 0 < δ) :
    (∫ z in beltG δ, trialTilt m γ x δ z ∂ν) ≤ 4 * beltBound ν m δ * width x := by
  have hu := (balancedPool_continuous m hx).integrable_of_hasCompactSupport
    (μ := ν) (HasCompactSupport.of_compactSpace _)
  have hl := integral_mono (trialTilt_int m hx hγ hg δ).integrableOn
    ((hu.const_mul 4).integrableOn (s := beltG δ)) (trialTilt_upper m hx hγ hg δ)
  rw [integral_const_mul] at hl
  rw [mul_assoc]
  exact hl.trans (mul_le_mul_of_nonneg_left (beltPool_bound m hx hw hδ) (by norm_num))

theorem trialIncrease_bound (m : ℕ) (hx : 0 ≤ x) (hw : width x ≤ 1 / 2)
    (hγ : 1 / 2 ≤ γ) (hg : γ ≤ 1) (hδ : 0 < δ) :
    0 ≤ trialIncrease ν m γ x δ ∧
      trialIncrease ν m γ x δ ≤ 4 * beltBound ν m δ * width x := by
  refine ⟨integral_nonneg fun z => sub_nonneg.mpr (trialTilt_sandwich m hx hγ hg z).1, ?_⟩
  have h := trialTilt_belt_bound (ν := ν) m hx hw hγ hg hδ
  rw [trialTilt_belt m hx hγ hg δ] at h
  exact le_trans (le_add_of_nonneg_left (beltPool_nonneg ν m hx δ)) h

omit [IsFiniteMeasure ν] in
theorem trialTilt_error (ν : Measure Circle) (m : ℕ) (hx : 0 ≤ x)
    (hγ : 1 / 2 ≤ γ) (hg : γ ≤ 1) (δ : ℝ) :
    (∫ z, |trialTilt m γ x δ z - balancedPool m x z| ∂ν) = trialIncrease ν m γ x δ := by
  rw [trialIncrease_eq]
  exact integral_congr_ae (ae_of_all _ fun z =>
    abs_of_nonneg (sub_nonneg.mpr ((trialTilt_bounds m hx hγ hg δ).2.1 z)))

omit [IsFiniteMeasure ν] in
theorem trialTilt_cost [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (m : ℕ) (hx : 0 ≤ x) (hγ : 1 / 2 ≤ γ) (hg : γ ≤ 1) (δ : ℝ) :
    trialCost ν m γ (trialTilt m γ x δ) = (1 - γ) * trialIncrease ν m γ x δ := by
  have hu := (balancedPool_continuous m hx).integrable_of_hasCompactSupport
    (μ := ν) (HasCompactSupport.of_compactSpace _)
  rw [trialCost, trialIncrease_eq, integral_sub (trialTilt_int m hx hγ hg δ) hu,
    balancedPool_mass hν m hx]

end Thermal.Stability.Rate.Leading
