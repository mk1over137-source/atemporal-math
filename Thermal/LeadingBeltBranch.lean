/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingBeltMarked
public import Thermal.LeadingCommon

@[expose] public section

/-!
# The matched branch law

Use the exact product representation even when a comparison intensity
vanishes. The reference joint law is dominated uniformly in both width
and parameter and has exact one-point marginals.
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading.Belt

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {x γ δ : ℝ}
  {s : Circle → ℝ}

theorem opposite_inside (hx : 0 ≤ x) : ‖-poleAt x‖ < 1 := by
  rw [norm_neg]
  exact poleAt_internal hx

/-- Singleton and grouped reference law before cross interactions. -/
def branch (i : Fin (m + 1)) (hx : 0 ≤ x) (γ : ℝ) : (Fin (m + 1) → Circle) → ℝ :=
  joint i (poleAt x) (opposite_inside hx) γ

theorem branch_nonneg (i : Fin (m + 1)) (hx : 0 ≤ x) (γ : ℝ)
    (y : Fin (m + 1) → Circle) : 0 ≤ branch i hx γ y :=
  joint_nonneg i (poleAt_internal hx) (opposite_inside hx) γ y

private theorem ensemble_uniform (m : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ γ ∈ Icc (1 / 2 : ℝ) 1, ∀ y, Sharp.P m γ y ≤ B := by
  let S := Icc (1 / 2 : ℝ) 1 ×ˢ (univ : Set (Fin m → Circle))
  have hc : ContinuousOn (fun p : ℝ × (Fin m → Circle) => Sharp.P m p.1 p.2) S := by
    intro p hp
    have hγ := one_half_pos.trans_le hp.1.1
    have ha : ContinuousAt (fun q : ℝ × (Fin m → Circle) => angleCost m q.1) p :=
      (angleCost_continuousAt m hγ.le).comp (f := Prod.fst) continuousAt_fst
    have hd : Continuous (fun y : Fin m → Circle => chordProduct y) := by
      simpa only [show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] using
        (Weighted.continuous_weight (n := m) one_half_pos.le)
    have hr : ContinuousAt (fun q : ℝ × (Fin m → Circle) =>
        exp (-angleCost m q.1) / ((2 * π) ^ (1 - q.1)) ^ m) p := by
      fun_prop (disch := positivity)
    have hs : ContinuousAt (fun q : ℝ × (Fin m → Circle) => chordProduct q.2 ^ (2 * q.1)) p :=
      (hd.continuousAt.comp continuousAt_snd).rpow (by fun_prop) (Or.inr (mul_pos two_pos hγ))
    exact (hr.mul hs).continuousWithinAt
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hc
  refine ⟨|B| + 1, by positivity, fun γ hγ y => ?_⟩
  have h := hB (γ, y) ⟨hγ, mem_univ y⟩
  rw [Real.norm_eq_abs] at h
  exact (le_abs_self _).trans (h.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))

theorem branch_uniform (m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ γ ∈ Icc (1 / 2 : ℝ) 1, ∀ x : ℝ, ∀ hx : 0 ≤ x,
      ∀ i : Fin (m + 1), ∀ y, branch i hx γ y ≤ K * ∏ j, base i j x (y j) := by
  obtain ⟨B,hB,h⟩ := ensemble_uniform m
  refine ⟨(2 * π) ^ m * B, by positivity, ?_⟩
  intro γ hγ x hx i y
  let a := poleAt x
  have hb := opposite_inside hx
  change joint i a hb γ y ≤ _ * independent i a (-a) y
  rw [joint, independent_split, mul_left_comm ((2 * π) ^ m * B)]
  apply mul_le_mul_of_nonneg_left _ (poissonP_pos (poleAt_internal hx) _).le
  rw [ensembleAt, mul_right_comm, ← jac_as_product]
  exact mul_le_mul_of_nonneg_left (h γ hγ _) (Mobius.jac_pos hb _).le

private theorem ratio_factor (i : Fin (m + 1)) (γ x : ℝ) (s : Circle → ℝ)
    (y : Fin (m + 1) → Circle) :
    (∏ j, ratio i j γ x s (y j)) =
      (s (y i) / poissonP (poleAt x) (y i)) ^ (1 - γ) *
        groupRatio m (-poleAt x) γ s (others i y) := by
  rw [Fin.prod_univ_succAbove _ i]
  simp [ratio, intensityAt, Fin.succAbove_ne, balancedA, balancedC, groupRatio, others]

theorem branch_identity (hν : ν.real univ = 2 * π) (i : Fin (m + 1)) (hx : 0 ≤ x)
    (hγ : 0 ≤ γ) (hg : γ < 1) (hs : ∀ z, 0 ≤ s z) {y : Fin (m + 1) → Circle}
    (hy : Function.Injective y) :
    ((m + 1 : ℕ) : ℝ) * balancedW ν m γ x s y =
      branch i hx γ y * crossProduct i (poleAt x) (-poleAt x) γ y * ∏ j, ratio i j γ x s (y j) := by
  by_cases h : ∀ j, 0 < s (y j)
  · have he : ((m + 1 : ℕ) : ℝ) * exp (threshold (m + 1) γ) * branchCoeff m γ = 1 := by
      rw [mul_right_comm, branchCoeff_total, ← exp_add, neg_add_cancel, exp_zero]
    rw [balancedW, balancedPool, weight_factor hν (poleAt_internal hx) (opposite_inside hx) i hγ hy h,
      ratio_factor, branch]
    simp only [← mul_assoc, he, one_mul]
  push Not at h
  obtain ⟨j,hj⟩ := h
  have hz := le_antisymm hj (hs _)
  have h₀ := Real.zero_rpow (sub_pos.mpr hg).ne'
  have hr : ratio i j γ x s (y j) = 0 := by rw [ratio, hz, zero_div, h₀]
  rw [Finset.prod_eq_zero (Finset.mem_univ j) hr, mul_zero]
  unfold balancedW weight
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hz, h₀, mul_zero]), mul_zero, mul_zero,
    mul_zero]

theorem branch_integral (hν : ν.real univ = 2 * π) (i l : Fin (m + 1)) (hx : 0 ≤ x)
    (hγ : 0 ≤ γ) (hM : Measurable s) (δ : ℝ) :
    (∫ y, branch i hx γ y * markWeight i l γ x δ s (y l) ∂configBase ν (m + 1)) =
      oneMass ν i l γ x δ s := by
  have ha := poleAt_internal hx
  have hb := opposite_inside hx
  have he : coord ν (branch i hx γ) l = law ν (base i l x) := by
    by_cases hl : l = i
    · subst l
      rw [base, labelled, ite_eq_left rfl]
      exact joint_first ν hν i ha hb hγ
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hl
    rw [base, labelled, ite_eq_right (i.succAbove_ne j)]
    exact joint_other ν hν i j ha hb hγ
  have hh := congrArg (fun μ => ∫ z, markWeight i l γ x δ s z ∂μ) he
  dsimp only [coord, branch] at hh
  rw [integral_map (measurable_pi_apply l).aemeasurable (mark_meas i l hx hM γ δ).aestronglyMeasurable,
    integral_law _ (joint_continuous i ha hb hγ).measurable (joint_nonneg i ha hb γ),
    integral_law _ (base_cont i l hx).measurable (fun z => (base_pos i l hx z).le)] at hh
  exact hh

theorem balancedW_int (ν : Measure Circle) [ν.IsHaarMeasure] (m : ℕ) (hx : 0 ≤ x)
    (hγ : 0 ≤ γ) (hg : γ ≤ 1) (hM : Measurable s) (hs : ∀ z, 0 ≤ s z) (hi : Integrable s ν) :
    Integrable (balancedW ν m γ x s) (configBase ν (m + 1)) := by
  have ha := poleAt_internal hx
  have hb := opposite_inside hx
  exact (weight_integrable _ hγ hg (profile_continuous ν (pool_continuous m ha hb)
    (fun z => (pool_pos m ha hb z).le)) hM hs hi).const_mul _

end Thermal.Stability.Rate.Leading.Belt
