/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateTrialBound

@[expose] public section

/-!
# A polynomial lower factor for opposite parameters

This estimate holds before restricting the distinguished coordinate and
the others to their respective caps.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius
open scoped ComplexConjugate

variable {m : ℕ} {a : ℂ} {γ : ℝ}

theorem chord_le_two (z w : Circle) : dist z w ≤ 2 := by
  change dist (z : ℂ) (w : ℂ) ≤ 2
  exact (dist_le_norm_add_norm _ _).trans (by rw [Circle.norm_coe, Circle.norm_coe]; norm_num)

theorem pole_denom_upper (a : ℂ) (z : Circle) : ‖1 - a * (z : ℂ)‖ ≤ 1 + ‖a‖ := by
  exact (norm_sub_le _ _).trans (by rw [norm_one, norm_mul, Circle.norm_coe, mul_one])

theorem pole_opposite (a : ℂ) : ‖1 - a * conj (-a)‖ = 1 + ‖a‖ ^ 2 := by
  rw [map_neg, mul_neg, sub_neg_eq_add, Complex.mul_conj', ← Complex.ofReal_pow,
    ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem crossFactor_opposite (ha : ‖a‖ < 1) (z w : Circle) :
    dist z w / 2 ≤ crossFactor a (-a) z w := by
  have hh : ‖-a‖ < 1 := by rwa [norm_neg]
  have hd : ‖1 - -a * (z : ℂ)‖ * ‖1 - a * (w : ℂ)‖ ≤ 2 * (1 + ‖a‖ ^ 2) := by
    refine (mul_le_mul (pole_denom_upper (-a) z) (pole_denom_upper a w)
      (norm_nonneg _) (by positivity)).trans ?_
    rw [norm_neg]
    nlinarith [sq_nonneg (1 - ‖a‖)]
  rw [crossFactor, pole_opposite, le_div_iff₀ (mul_pos (pole_denom hh z) (pole_denom ha w))]
  exact (mul_le_mul_of_nonneg_left hd (show 0 ≤ dist z w / 2 by positivity)).trans_eq
    (by ring)

/-- Each factor lies between zero and one. -/
def chordSq (z w : Circle) : ℝ := dist z w ^ 2 / 4

theorem chordSq_nonneg (z w : Circle) : 0 ≤ chordSq z w :=
  div_nonneg (sq_nonneg _) (by norm_num)

theorem chordSq_le_one (z w : Circle) : chordSq z w ≤ 1 := by
  unfold chordSq
  nlinarith [dist_nonneg (x := z) (y := w), chord_le_two z w]

theorem chordSq_le_cross (ha : ‖a‖ < 1) (hγ : 0 ≤ γ) (hg : γ ≤ 1) (z w : Circle) :
    chordSq z w ≤ crossFactor a (-a) z w ^ (2 * γ) := by
  have he : chordSq z w = (dist z w / 2) ^ (2 : ℝ) := by rw [rpow_two, chordSq]; ring
  rw [he]
  by_cases hx : z = w
  · rw [hx, dist_self, zero_div, rpow_two, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact rpow_nonneg (crossFactor_nonneg _ _ _ _) _
  have hd := half_pos (dist_pos.mpr hx)
  have h₁ : dist z w / 2 ≤ 1 := by linarith [chord_le_two z w]
  exact (rpow_le_rpow_of_exponent_ge hd h₁ (by linarith : 2 * γ ≤ 2)).trans
    (rpow_le_rpow hd.le (crossFactor_opposite ha z w) (by positivity))

/-- Product retained before the cap restrictions. -/
def coreFactor (i : Fin (m + 1)) (x : Fin (m + 1) → Circle) : ℝ :=
  ∏ j, chordSq (x i) (others i x j)

theorem coreFactor_continuous (i : Fin (m + 1)) : Continuous (coreFactor i) := by
  unfold coreFactor chordSq others
  fun_prop

theorem coreFactor_nonneg (i : Fin (m + 1)) (x : Fin (m + 1) → Circle) :
    0 ≤ coreFactor i x :=
  Finset.prod_nonneg fun _ _ => chordSq_nonneg _ _

theorem coreFactor_le_one (i : Fin (m + 1)) (x : Fin (m + 1) → Circle) :
    coreFactor i x ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => chordSq_nonneg _ _) (fun _ _ => chordSq_le_one _ _)

theorem coreFactor_le_cross (i : Fin (m + 1)) (ha : ‖a‖ < 1) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (x : Fin (m + 1) → Circle) : coreFactor i x ≤ crossProduct i a (-a) γ x :=
  Finset.prod_le_prod₀ (fun _ _ => chordSq_nonneg _ _)
    (fun _ _ => chordSq_le_cross ha hγ hg _ _)

theorem core_le_weight {ν : Measure Circle} [ν.IsHaarMeasure] (hν : ν.real Set.univ = 2 * π)
    (i : Fin (m + 1)) (ha : ‖a‖ < 1) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    {x : Fin (m + 1) → Circle} (hx : Function.Injective x) :
    branchCoeff m γ * joint i a (b := -a) (by rwa [norm_neg]) γ x * coreFactor i x ≤
      weight ν γ (pool m a (-a)) (pool m a (-a)) x := by
  have hb : ‖-a‖ < 1 := by rwa [norm_neg]
  apply le_trans _ (weight_first hν ha hb i hγ hg hx)
  exact mul_le_mul_of_nonneg_left (coreFactor_le_cross i ha hγ hg x)
    (mul_nonneg (branchCoeff_pos m γ).le (joint_nonneg i ha hb γ x))

end Thermal.Stability.Rate
