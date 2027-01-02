/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateFrameMoment

@[expose] public section

/-!
# Controlling the original poles by centring and retention
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius
open scoped ComplexConjugate

theorem pairFit.centre_bound {ν : Measure Circle} [ν.IsHaarMeasure]
    {a b : ℂ} {m : ℕ} {u ρ : Circle → ℝ} {H p : ℝ}
    (h : pairFit ν m u a b H) (hν : ν.real Set.univ = 2 * π) (hm : 0 < m)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hH : H ≤ 1 / 64)
    (du : Profile ν u) (dr : Profile ν ρ) (hu : (∫ z, u z ∂ν) = ↑(m + 1 : ℕ))
    (hr : (∫ z, ρ z ∂ν) = ↑(m + 1 : ℕ)) (hz : (∫ z, ρ z • (z : ℂ) ∂ν) = 0)
    (hp : 0 ≤ p) (hq : 2 * (m + 1 : ℝ) * p ≤ 1 / 8)
    (hc : ∀ᵐ z ∂ν, (1 - p) * u z ≤ ρ z) :
    ‖a + m * b‖ ≤ (m + 1 : ℝ) / 4 + 1 / 8 := by
  have hl := h.first_bound hν hm ha hb hH
  have hr' := (first_diff du dr).trans (retention_distance du.mass dr.mass du.nn hu hr hp hc)
  rw [hz, sub_zero] at hr'
  push_cast at hr'
  have hi := norm_sub_norm_le (conj (a + (m : ℂ) * b)) (∫ z, u z • (z : ℂ) ∂ν)
  rw [Complex.norm_conj, norm_sub_rev] at hi
  linarith only [hi, hl, hr', hq]
end Thermal.Stability.Rate
