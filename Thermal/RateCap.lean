/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateLoss

@[expose] public section

/-!
# Disjoint caps and the retained fraction on a labelled branch

Use the strict chord cutoffs of the paper. The group cap applies to
every position other than the chosen singleton.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Set

variable {m : ℕ} {i k : Fin (m + 1)} {x : Fin (m + 1) → Circle}

/-- The single positive cap and the remaining negative caps. -/
def capEvent (i : Fin (m + 1)) : Set (Fin (m + 1) → Circle) :=
  {x | dist (x i) 1 < 1 ∧ ∀ j, dist (others i x j) (-1) < 1}

theorem capEvent_measurable (i : Fin (m + 1)) : MeasurableSet (capEvent i) := by
  unfold capEvent
  rw [ofPred_and, ofPred_forall]
  apply MeasurableSet.inter (measurableSet_lt (by fun_prop) measurable_const)
  exact MeasurableSet.iInter fun j => measurableSet_lt
    (by unfold others; fun_prop) measurable_const

theorem cap_group (hx : x ∈ capEvent i) (hk : k ≠ i) : dist (x k) (-1) < 1 := by
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
  exact hx.2 j

theorem opposite_distance : dist (1 : Circle) (-1) = 2 := by
  have h := chord_square (1 : Circle) (-1)
  simp only [Circle.coe_one, Circle.coe_neg, map_neg, map_one, one_mul, Complex.neg_re,
    Complex.one_re] at h
  nlinarith [dist_nonneg (x := (1 : Circle)) (y := -1)]

theorem cap_unique (hx : x ∈ capEvent i) (hk : x ∈ capEvent k) : k = i := by
  by_contra h
  have ht := dist_triangle (1 : Circle) (x k) (-1)
  rw [opposite_distance, dist_comm 1] at ht
  linarith [cap_group hx h, hk.1]

theorem coreLoss_outside (h : x ∉ capEvent i) : 1 ≤ coreLoss i x := by
  obtain ⟨h₁, h₂, _⟩ := coreLoss_bounds i x
  by_cases hi : dist (x i) 1 < 1
  · have hn : ¬∀ j, dist (others i x j) (-1) < 1 := fun he => h ⟨hi, he⟩
    obtain ⟨j, hj⟩ := not_forall.mp hn
    exact le_trans (by nlinarith [le_of_not_gt hj]) (h₂ j)
  · exact le_trans (by nlinarith [le_of_not_gt hi]) h₁

/-- Fraction of the unrestricted density kept on this branch. -/
def kept (i : Fin (m + 1)) : (Fin (m + 1) → Circle) → ℝ :=
  (capEvent i).indicator (coreFactor i)

theorem kept_measurable (i : Fin (m + 1)) : Measurable (kept i) :=
  (coreFactor_continuous i).measurable.indicator (capEvent_measurable i)

theorem kept_integrable (i : Fin (m + 1)) (μ : Measure (Fin (m + 1) → Circle))
    [IsFiniteMeasure μ] : Integrable (kept i) μ :=
  ((coreFactor_continuous i).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).indicator (capEvent_measurable i)

theorem kept_nonneg (i : Fin (m + 1)) (x : Fin (m + 1) → Circle) : 0 ≤ kept i x :=
  indicator_nonneg (fun _ _ => coreFactor_nonneg i _) _

theorem kept_le (i : Fin (m + 1)) (x : Fin (m + 1) → Circle) : kept i x ≤ coreFactor i x := by
  by_cases h : x ∈ capEvent i
  · rw [kept, indicator_of_mem h]
  · rw [kept, indicator_of_notMem h]
    exact coreFactor_nonneg i x

theorem kept_le_one (i : Fin (m + 1)) (x : Fin (m + 1) → Circle) : kept i x ≤ 1 :=
  (kept_le i x).trans (coreFactor_le_one i x)

theorem kept_lower (i : Fin (m + 1)) (x : Fin (m + 1) → Circle) :
    1 - coreLoss i x ≤ kept i x := by
  unfold kept
  by_cases h : x ∈ capEvent i
  · rw [indicator_of_mem h]
    linarith [(coreLoss_bounds i x).2.2]
  · rw [indicator_of_notMem h]
    exact sub_nonpos.mpr (coreLoss_outside h)

theorem kept_mean {ν : Measure Circle} [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (i : Fin (m + 1)) {a : ℂ} (ha : ‖a‖ < 1) {γ : ℝ} (hγ : 0 ≤ γ) :
    let μ := law (Measure.pi fun _ => ν) (joint i a (b := -a) (by rwa [norm_neg]) γ)
    1 - (2 * (m + 1 : ℝ) + m) * (1 - a.re) ≤ (∫ x, kept i x ∂μ) ∧
      (∫ x, kept i x ∂μ) ≤ 1 := by
  have hb : ‖-a‖ < 1 := by rwa [norm_neg]
  intro μ
  let _ : IsProbabilityMeasure μ := joint_probability ν hν i ha hb hγ
  have h₁ : (∫ _x, (1 : ℝ) ∂μ) = 1 := by rw [integral_const, probReal_univ, one_smul]
  have hi := (coreLoss_continuous i).integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  refine ⟨?_, (integral_mono (kept_integrable i μ) (integrable_const (1 : ℝ))
    (kept_le_one i)).trans_eq h₁⟩
  calc
    _ ≤ 1 - ∫ x, coreLoss i x ∂μ := sub_le_sub_left (coreLoss_le hν i ha hγ) _
    _ = ∫ x, 1 - coreLoss i x ∂μ := by
      rw [integral_sub (integrable_const _) hi, h₁]
    _ ≤ _ := integral_mono ((integrable_const _).sub hi) (kept_integrable i μ) (kept_lower i)

end Thermal.Stability.Rate
