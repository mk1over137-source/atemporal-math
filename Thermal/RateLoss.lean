/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateMomentCap

@[expose] public section

/-!
# An additive estimate for the core loss

A squared distance pays for each possible cap exclusion. Add the losses
of the individual chords to control the truncation within the caps.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius

theorem prod_loss {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h₀ : ∀ j, 0 ≤ f j) (h₁ : ∀ j, f j ≤ 1) :
    1 - (∏ j ∈ s, f j) ≤ ∑ j ∈ s, (1 - f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have hp := Finset.prod_le_one₀ (s := s) (f := f) (fun k _ => h₀ k) (fun k _ => h₁ k)
    linarith [mul_nonneg (sub_nonneg.mpr (h₁ j)) (sub_nonneg.mpr hp)]

variable {m : ℕ} {a : ℂ} {γ : ℝ}

/-- One nonnegative charge for each possible loss. -/
def coreLoss (i : Fin (m + 1)) (x : Fin (m + 1) → Circle) : ℝ :=
  dist (x i) 1 ^ 2 + (∑ j, dist (others i x j) (-1) ^ 2) +
    ∑ j, (1 - chordSq (x i) (others i x j))

theorem coreLoss_continuous (i : Fin (m + 1)) : Continuous (coreLoss i) := by
  unfold coreLoss others chordSq
  fun_prop

theorem coreLoss_bounds (i : Fin (m + 1)) (x : Fin (m + 1) → Circle) :
    dist (x i) 1 ^ 2 ≤ coreLoss i x ∧
      (∀ j, dist (others i x j) (-1) ^ 2 ≤ coreLoss i x) ∧
      1 - coreFactor i x ≤ coreLoss i x := by
  have h₁ : 0 ≤ ∑ j, dist (others i x j) (-1) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h₂ : 0 ≤ ∑ j, (1 - chordSq (x i) (others i x j)) :=
    Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (chordSq_le_one _ _)
  have h₀ := sq_nonneg (dist (x i) 1)
  unfold coreLoss
  refine ⟨by linarith, fun j => ?_, ?_⟩
  · have h : dist (others i x j) (-1) ^ 2 ≤ ∑ k, dist (others i x k) (-1) ^ 2 :=
      Finset.single_le_sum (f := fun k => dist (others i x k) (-1) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
    linarith
  · unfold coreFactor
    refine (prod_loss _ (fun _ => chordSq_nonneg _ _) (fun _ => chordSq_le_one _ _)).trans ?_
    exact le_add_of_nonneg_left (add_nonneg h₀ h₁)

variable {ν : Measure Circle} [ν.IsHaarMeasure] (hν : ν.real Set.univ = 2 * π)

include hν

theorem coreLoss_mean (i : Fin (m + 1)) (ha : ‖a‖ < 1) (hγ : 0 ≤ γ) :
    (∫ x, coreLoss i x
      ∂law (Measure.pi fun _ => ν) (joint i a (b := -a) (by rwa [norm_neg]) γ)) =
      2 * (m + 1 : ℝ) * (1 - a.re) + m * ((1 - ‖a‖ ^ 2) / 2) := by
  have hb : ‖-a‖ < 1 := by rwa [norm_neg]
  let μ := law (Measure.pi fun _ => ν) (joint i a hb γ)
  let _ : IsProbabilityMeasure μ := joint_probability ν hν i ha hb hγ
  have hi : Integrable (fun x => dist (x i) 1 ^ 2) μ := by
    have hc : Continuous (fun x : Fin (m + 1) → Circle => dist (x i) 1 ^ 2) := by fun_prop
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj (j : Fin m) : Integrable (fun x => dist (others i x j) (-1) ^ 2) μ := by
    have hc : Continuous (fun x => dist (others i x j) (-1) ^ 2) := by unfold others; fun_prop
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hk (j : Fin m) : Integrable (fun x => 1 - chordSq (x i) (others i x j)) μ := by
    have hc : Continuous (fun x => 1 - chordSq (x i) (others i x j)) := by
      unfold others chordSq
      fun_prop
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hJ := integrable_finsetSum Finset.univ (fun j _ => hj j)
  have hK := integrable_finsetSum Finset.univ (fun j _ => hk j)
  have hI : Integrable (fun x => dist (x i) 1 ^ 2 + ∑ j, dist (others i x j) (-1) ^ 2) μ :=
    hi.add hJ
  unfold coreLoss
  rw [integral_add hI hK, integral_add hi hJ,
    integral_finsetSum _ (fun j _ => hj j), integral_finsetSum _ (fun j _ => hk j)]
  simp only [μ, joint_square_first hν i ha hb hγ, joint_square_other hν i _ ha hb hγ,
    joint_opposite_chord hν i _ ha hγ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Complex.neg_re]
  ring

theorem coreLoss_le (i : Fin (m + 1)) (ha : ‖a‖ < 1) (hγ : 0 ≤ γ) :
    (∫ x, coreLoss i x
      ∂law (Measure.pi fun _ => ν) (joint i a (b := -a) (by rwa [norm_neg]) γ)) ≤
      (2 * (m + 1 : ℝ) + m) * (1 - a.re) := by
  rw [coreLoss_mean hν i ha hγ, add_mul]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  nlinarith [Complex.re_le_norm a, sq_nonneg (1 - ‖a‖)]

end Thermal.Stability.Rate
