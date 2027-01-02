/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateStatement

@[expose] public section

/-!
# Transfer for the entropy tail
-/

open Real

noncomputable section

namespace Thermal.Stability.Rate

/-- Each of the two linear factors can be paid for by a quarter exponent. -/
private lemma criticalBound {x : ℝ} (hx : 0 ≤ x) : (1 + x) * width x * x ≤ 16 := by
  have h : 1 + x ≤ 4 * exp (x / 4) := by linarith [add_one_le_exp (x / 4)]
  unfold width
  rw [neg_div, exp_neg, ← div_eq_mul_inv, div_mul_eq_mul_div, div_le_iff₀ (exp_pos _)]
  calc
    (1 + x) * x ≤ (4 * exp (x / 4)) * (4 * exp (x / 4)) :=
      mul_le_mul h (by linarith) hx (by positivity)
    _ = 16 * exp (x / 2) := by
      rw [show x / 2 = x / 4 + x / 4 by ring, exp_add]
      ring

/-- Multiplying the rate by logarithmic width still gives a bounded function. -/
private lemma scaleMoment {γ : ℝ} (hγ : 0 < γ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 0 ≤ x → scale γ x * x ≤ K := by
  by_cases h : γ < 1 / 2
  · refine ⟨1 / γ, by positivity, fun x _ => ?_⟩
    rw [scale, ite_eq_left h, neg_mul, exp_neg, inv_mul_eq_div,
      div_le_div_iff₀ (exp_pos _) hγ, one_mul, mul_comm x]
    exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  refine ⟨16, by norm_num, fun x hx => ?_⟩
  rw [scale, ite_eq_right h]
  split
  · exact criticalBound hx
  · have hw : 0 ≤ width x := (exp_pos _).le
    exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hw
      (le_add_of_nonneg_right hx)) hx).trans (criticalBound hx)

/-- At the transition the exponential dominates the linear factor from t = 1 on. -/
private lemma criticalDecrease {x t : ℝ} (ht : 1 ≤ t) (htx : t ≤ x) :
    (1 + x) * width x ≤ (1 + t) * width t := by
  have h : 1 + x ≤ (1 + t) * exp ((x - t) / 2) := by
    calc
      1 + x ≤ (1 + t) * ((x - t) / 2 + 1) := by
        linarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr htx)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) (by linarith)
  calc
    (1 + x) * width x ≤ (1 + t) * exp ((x - t) / 2) * width x :=
      mul_le_mul_of_nonneg_right h (exp_pos _).le
    _ = (1 + t) * width t := by
      unfold width
      rw [mul_assoc, ← exp_add, show (x - t) / 2 + -x / 2 = -t / 2 by ring]

/-- A one-sided bound for the entropy shift suffices even when x is much larger. -/
private lemma shiftScale {γ x t D : ℝ} (hγ : 0 ≤ γ) (ht : 1 ≤ t)
    (hD : 0 ≤ D) (h : t ≤ x + D) : scale γ x ≤ exp D * scale γ t := by
  unfold scale
  by_cases hsmall : γ < 1 / 2
  · rw [ite_eq_left hsmall, ite_eq_left hsmall, ← exp_add, exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left h hγ, mul_le_mul_of_nonneg_right hsmall.le hD]
  have hw : width x ≤ exp D * width t := by
    unfold width
    rw [← exp_add, exp_le_exp]
    linarith
  rw [ite_eq_right hsmall, ite_eq_right hsmall]
  by_cases heq : γ = 1 / 2
  · rw [ite_eq_left heq, ite_eq_left heq]
    have ht' : 0 ≤ 1 + t := by linarith
    rcases le_total x t with hxt | htx
    · rw [mul_left_comm (exp D)]
      exact mul_le_mul (add_le_add_right hxt _) hw (exp_pos _).le ht'
    · exact (criticalDecrease ht htx).trans
        (le_mul_of_one_le_left (mul_nonneg ht' (exp_pos _).le) (one_le_exp_iff.mpr hD))
  · rw [ite_eq_right heq, ite_eq_right heq]
    exact hw

/-- A bounded residual cost lets the entropy threshold replace logarithmic width. -/
theorem transfer_proved : ∀ γ : ℝ, 0 < γ → γ < 1 → transfer γ := by
  intro γ hγ _ C R hC hR
  obtain ⟨K, hK, bound⟩ := scaleMoment hγ
  refine ⟨exp (C * (1 + R * K)), exp_pos _, ?_⟩
  intro x p t hx _ hp ht h
  have hx' : 0 ≤ x := zero_le_one.trans hx
  have hpx : p * x ≤ R * K := by
    refine (mul_le_mul_of_nonneg_right hp hx').trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (bound x hx') hR.le
  apply shiftScale hγ.le ht (by positivity)
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add_right hpx _) hC.le) _)

end Thermal.Stability.Rate
