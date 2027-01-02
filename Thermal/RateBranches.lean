/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCap

@[expose] public section

/-!
# Adding the disjoint labelled branches

Only one label can meet the cap conditions at a fixed configuration.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius Set

variable {m : ℕ} {a : ℂ} {γ : ℝ}

/-- The core contribution assigned to one label, before normalization. -/
def coreBranch (i : Fin (m + 1)) (ha : ‖a‖ < 1) (γ : ℝ) (x : Fin (m + 1) → Circle) : ℝ :=
  branchCoeff m γ * joint i a (b := -a) (by rwa [norm_neg]) γ x * kept i x

/-- All the retained branches together. -/
def coreSum (m : ℕ) (ha : ‖a‖ < 1) (γ : ℝ) (x : Fin (m + 1) → Circle) : ℝ :=
  ∑ i, coreBranch i ha γ x

theorem coreBranch_measurable (i : Fin (m + 1)) (ha : ‖a‖ < 1) (hγ : 0 ≤ γ) :
    Measurable (coreBranch i ha γ) :=
  (measurable_const.mul (joint_continuous i ha (b := -a) (by rwa [norm_neg]) hγ).measurable).mul
    (kept_measurable i)

theorem coreBranch_nonneg (i : Fin (m + 1)) (ha : ‖a‖ < 1) (γ : ℝ) (x : Fin (m + 1) → Circle) :
    0 ≤ coreBranch i ha γ x :=
  mul_nonneg (mul_nonneg (branchCoeff_pos m γ).le
    (joint_nonneg i ha (b := -a) (by rwa [norm_neg]) γ x)) (kept_nonneg i x)

theorem coreBranch_le (i : Fin (m + 1)) (ha : ‖a‖ < 1) (γ : ℝ) (x : Fin (m + 1) → Circle) :
    coreBranch i ha γ x ≤ branchCoeff m γ * joint i a (b := -a) (by rwa [norm_neg]) γ x :=
  mul_le_of_le_one_right (mul_nonneg (branchCoeff_pos m γ).le
    (joint_nonneg i ha (b := -a) (by rwa [norm_neg]) γ x)) (kept_le_one i x)

theorem coreBranch_zero {i : Fin (m + 1)} {x : Fin (m + 1) → Circle} (ha : ‖a‖ < 1)
    (γ : ℝ) (h : x ∉ capEvent i) : coreBranch i ha γ x = 0 := by
  rw [coreBranch, kept, indicator_of_notMem h, mul_zero]

theorem coreSum_nonneg (m : ℕ) (ha : ‖a‖ < 1) (γ : ℝ) (x : Fin (m + 1) → Circle) :
    0 ≤ coreSum m ha γ x :=
  Finset.sum_nonneg fun _ _ => coreBranch_nonneg _ ha γ x

theorem coreSum_measurable (m : ℕ) (ha : ‖a‖ < 1) (hγ : 0 ≤ γ) :
    Measurable (coreSum m ha γ) :=
  Finset.measurable_fun_sum _ fun i _ => coreBranch_measurable i ha hγ

theorem coreSum_zero (ha : ‖a‖ < 1) (γ : ℝ) {x : Fin (m + 1) → Circle}
    (h : ∀ i, x ∉ capEvent i) : coreSum m ha γ x = 0 :=
  Finset.sum_eq_zero fun i _ => coreBranch_zero ha γ (h i)

theorem coreSum_eq (ha : ‖a‖ < 1) (γ : ℝ) {x : Fin (m + 1) → Circle}
    {i : Fin (m + 1)} (h : x ∈ capEvent i) : coreSum m ha γ x = coreBranch i ha γ x :=
  Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    (fun _ _ hk => coreBranch_zero ha γ fun hx => hk (cap_unique h hx))

variable {ν : Measure Circle}

theorem coreBranch_integrable [IsFiniteMeasure ν] (i : Fin (m + 1))
    (ha : ‖a‖ < 1) (hγ : 0 ≤ γ) :
    Integrable (coreBranch i ha γ) (Measure.pi fun _ => ν) := by
  have hb : ‖-a‖ < 1 := by rwa [norm_neg]
  have hi := (joint_continuous i ha hb hγ).integrable_of_hasCompactSupport
    (μ := Measure.pi fun _ => ν) (HasCompactSupport.of_compactSpace _)
  refine (hi.const_mul (branchCoeff m γ)).mono' (coreBranch_measurable i ha hγ).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (coreBranch_nonneg i ha γ x)]
  exact coreBranch_le i ha γ x

theorem coreSum_integrable [IsFiniteMeasure ν] (m : ℕ) (ha : ‖a‖ < 1) (hγ : 0 ≤ γ) :
    Integrable (coreSum m ha γ) (Measure.pi fun _ => ν) :=
  integrable_finsetSum _ fun i _ => coreBranch_integrable i ha hγ

theorem coreSum_integral [IsFiniteMeasure ν] (m : ℕ) (ha : ‖a‖ < 1) (hγ : 0 ≤ γ) :
    (∫ x, coreSum m ha γ x ∂Measure.pi (fun _ => ν)) =
      ∑ i : Fin (m + 1), ∫ x, coreBranch i ha γ x ∂Measure.pi (fun _ => ν) :=
  integral_finsetSum _ fun i _ => coreBranch_integrable i ha hγ

variable [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)

include hν

theorem coreSum_point (ha : ‖a‖ < 1) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    {x : Fin (m + 1) → Circle} (hx : Function.Injective x) :
    coreSum m ha γ x ≤ weight ν γ (pool m a (-a)) (pool m a (-a)) x := by
  have hb : ‖-a‖ < 1 := by rwa [norm_neg]
  by_cases h : ∃ i, x ∈ capEvent i
  · obtain ⟨i, hi⟩ := h
    rw [coreSum_eq ha γ hi, coreBranch]
    refine le_trans ?_ (core_le_weight hν i ha hγ hg hx)
    exact mul_le_mul_of_nonneg_left (kept_le i x)
      (mul_nonneg (branchCoeff_pos m γ).le (joint_nonneg i ha hb γ x))
  rw [coreSum_zero ha γ (not_exists.mp h)]
  exact weight_nonneg ν γ _ (fun z => (pool_pos m ha hb z).le) x

theorem coreSum_weight (m : ℕ) (ha : ‖a‖ < 1) (hγ : 0 ≤ γ) (hg : γ ≤ 1) :
    coreSum m ha γ ≤ᵐ[Measure.pi (fun _ => ν)] weight ν γ (pool m a (-a)) (pool m a (-a)) := by
  let _ := Weighted.haar_nullSingleton ν
  exact (distinct_ae ν).mono fun _ hx => coreSum_point hν ha hγ hg hx

end Thermal.Stability.Rate
