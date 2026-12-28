/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Assisted by OpenAI Codex.
-/
import Thermal.EqualHighCompetitor
import Thermal.EqualGibbsDual

/-!
# Nonattainment above inverse temperature two

The free-energy bound at every exponent above one gives its slope
inequality. Equality at one interior exponent would force equality at
the threshold and the minimum possible interaction at that marginal.
The threshold Gibbs law has full support, contradicting the variation.
-/

open MeasureTheory Set Real Filter

noncomputable section

namespace Thermal

open Cayley

variable {n : ℕ} {γ : ℝ} {ρ : Circle → ℝ} {P : (Fin n → Circle) → ℝ}

private theorem nonnegative_slope {a b : ℝ}
    (h : ∀ t : ℝ, 1 < t → 0 ≤ t * a + b) : 0 ≤ a := by
  by_contra! ha
  obtain ⟨t, ht⟩ := exists_gt (max 1 (b / (-a)))
  have hp := (div_lt_iff₀ (neg_pos.mpr ha)).mp ((le_max_right _ _).trans_lt ht)
  linarith only [h t ((le_max_left _ _).trans_lt ht), hp]

private theorem slope_bound (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (hn : 0 < n) (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (hP : Measurable P) (hp : ∀ x, 0 ≤ P x)
    (hm : HasSummedMarginal (Measure.pi fun _ : Fin n => ν) ν P ρ)
    (h1 : ∫ x, P x ∂Measure.pi (fun _ : Fin n => ν) = 1)
    (hE : Integrable (fun x => P x * log (P x)) (Measure.pi fun _ : Fin n => ν))
    (hH : Integrable (fun x => P x * pairSum x) (Measure.pi fun _ : Fin n => ν))
    (hS : Integrable (fun y => ρ y * log (ρ y)) ν) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    0 ≤ 2 * (∫ x, P x * pairSum x ∂μ) + n * log (2 * π) -
      (∫ y, ρ y * circlePotential ν ρ y ∂ν) + ∫ y, ρ y * log (ρ y) ∂ν := by
  let μ := Measure.pi fun _ : Fin n => ν
  apply nonnegative_slope (b := (∫ x, P x * log (P x) ∂μ) +
    log n.factorial - (∫ y, ρ y * log (ρ y) ∂ν))
  intro t ht
  have h := circle_all ν hν (one_pos.trans ht) hn hρ h0 hP hp hm h1 hE hH hS
  rw [cost, ite_eq_right ht.not_ge] at h
  dsimp only [μ] at h ⊢
  linarith only [h]

/-- The sharp free-energy bound cannot be attained above inverse temperature two
by a finite joint density with two or more particles. -/
theorem circle_strict (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (hγ : 1 < γ) (hn : 1 < n)
    (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (hP : Measurable P) (hp : ∀ x, 0 ≤ P x)
    (hm : HasSummedMarginal (Measure.pi fun _ : Fin n => ν) ν P ρ)
    (h1 : ∫ x, P x ∂Measure.pi (fun _ : Fin n => ν) = 1)
    (hE : Integrable (fun x => P x * log (P x)) (Measure.pi fun _ : Fin n => ν))
    (hH : Integrable (fun x => P x * pairSum x) (Measure.pi fun _ : Fin n => ν))
    (hS : Integrable (fun y => ρ y * log (ρ y)) ν) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    γ * (∫ y, ρ y * circlePotential ν ρ y ∂ν) + (1 - γ) * (∫ y, ρ y * log (ρ y) ∂ν) -
      cost n γ < 2 * γ * (∫ x, P x * pairSum x ∂μ) + ∫ x, P x * log (P x) ∂μ := by
  have hN := Nat.zero_lt_of_lt hn
  have h₁ := circle_bound ν hν one_pos le_rfl hN hρ h0 hP hp hm h1 hE hH hS
  have h₂ := slope_bound ν hν hN hρ h0 hP hp hm h1 hE hH hS
  by_contra! ht
  rw [cost, ite_eq_right hγ.not_ge] at ht
  dsimp only at h₁ h₂ ht
  have hpos : ∀ᵐ x ∂Measure.pi (fun _ => ν), 0 < P x := by
    refine circle_pos_of_eq ν hν hN hρ h0 hP hp hm h1 hE hH hS (le_antisymm h₁ ?_)
    rw [dysonCost_one]
    linarith only [ht, mul_nonneg (sub_nonneg.mpr hγ.le) h₂]
  obtain ⟨Q, hQ, hq, hm', h1', hE', hH', hlt⟩ :=
    Flip.competitor ν hn hP hp hpos hm h1 hE hH
  have h₃ := slope_bound ν hν hN hρ h0 hQ hq hm' h1' hE' hH' hS
  dsimp only at h₃
  rw [dysonCost_one] at h₁
  linarith only [h₁, ht, mul_nonneg (sub_nonneg.mpr hγ.le) h₃,
    mul_pos (sub_pos.mpr hγ) (sub_pos.mpr hlt)]

end Thermal
