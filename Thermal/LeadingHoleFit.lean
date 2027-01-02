/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingHoleComparison

@[expose] public section

/-!
# Fitting both retained groups to the original poles

No uniform decay rate for the initial relative integral is needed.
The individual group fits tend to zero because both are nonnegative.
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Hole


variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ}
  {δ : ℝ} {x : ℕ → ℝ} {Q : ℕ → (Fin (m + 1) → Circle) → ℝ} {u : ℕ → Circle → ℝ}

theorem group_limits (hν : ν.real univ = 2 * π) (hm : 0 < m)
    (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hx : Tendsto x atTop atTop)
    (hd : ∀ᶠ j in atTop, CircleData ν (Q j) (u j))
    (hs : ∀ᶠ j in atTop, ∀ᵐ y ∂configBase ν (m + 1), Q j y ≠ 0 → y ∈ ⋃ i, narrowCap δ i)
    (hr : Tendsto (fun j => relative ν (u j) (balancedPool m (x j))) atTop (𝓝 0)) :
    Tendsto (fun j => leftFit ν δ (x j) (u j)) atTop (𝓝 0) ∧
    Tendsto (fun j => rightFit ν m δ (x j) (u j)) atTop (𝓝 0) := by
  have h₀ := hx.eventually (eventually_ge_atTop 0)
  have hw := width_zero.comp hx
  have hv := hw.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)
  have hl : ∀ᶠ j in atTop, 0 ≤ leftFit ν δ (x j) (u j) ∧ 0 ≤ rightFit ν m δ (x j) (u j) := by
    filter_upwards [h₀, hd, hs] with j hj hj' hs'
    exact fit_lower hν hm hδ' hj hj' hs'
  have ht := (hr.const_mul 2).add
    ((hw.const_mul (charge ((2 * π)⁻¹ / 2) (tailCoeff m δ))).const_mul (ν.real univ))
  rw [mul_zero, mul_zero, mul_zero, add_zero] at ht
  constructor
  · refine squeeze_zero' (hl.mono fun _ h => h.1) ?_ ht
    filter_upwards [h₀, hv, hd, hl] with j hj hj' hd' hl'
    exact (le_add_of_nonneg_right hl'.2).trans (fit_upper hν hm hδ hδ' hj hj'.le hd')
  refine squeeze_zero' (hl.mono fun _ h => h.2) ?_ ht
  filter_upwards [h₀, hv, hd, hl] with j hj hj' hd' hl'
  exact (le_add_of_nonneg_left hl'.1).trans (fit_upper hν hm hδ hδ' hj hj'.le hd')

/-- A fit of the retained law with vanishing total price. -/
theorem retained_fit (hν : ν.real univ = 2 * π) (hm : 0 < m)
    (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hx : Tendsto x atTop atTop)
    (hd : ∀ᶠ j in atTop, CircleData ν (Q j) (u j))
    (hs : ∀ᶠ j in atTop, ∀ᵐ y ∂configBase ν (m + 1), Q j y ≠ 0 → y ∈ ⋃ i, narrowCap δ i)
    (hr : Tendsto (fun j => relative ν (u j) (balancedPool m (x j))) atTop (𝓝 0)) :
    ∃ H : ℕ → ℝ, Tendsto H atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, pairFit ν m (u j) (poleAt (x j)) (-poleAt (x j)) (H j) := by
  obtain ⟨h₁, h₂⟩ := group_limits hν hm hδ hδ' hx hd hs hr
  have he := h₁.add h₂
  rw [zero_add] at he
  refine ⟨_, he, ?_⟩
  filter_upwards [hd, hs] with j hj hj'
  exact fitted hm hδ' hj hj' (x j)

end Thermal.Stability.Rate.Leading.Hole
