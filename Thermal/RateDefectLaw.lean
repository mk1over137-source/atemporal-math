/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateDefectIdentity

@[expose] public section

/-!
# Recovering the full moment from fitted conditional data

The term paid for the discarded observations is linear in p.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {ρ u : Circle → ℝ}
  {m : ℕ} {a b : ℂ} {H d p s : ℝ}

theorem pairFit.moment (h : pairFit ν m u a b H)
    (hν : ν.real Set.univ = 2 * π) (hm : 0 < m) (du : Profile ν u)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hd : 0 < d) (hd' : d ≤ 1)
    (h₁ : ‖pole (-south d) a‖ ≤ 1 / 2) (h₂ : ‖pole (south d) b‖ ≤ 1 / 2) (hs : 0 < s) :
    axisMoment ν u ≤ H / s + 8 * ((m : ℝ) + 1) * exp (4 * s) * d := by
  obtain ⟨f, g, df, dg, hf, hg, he, hh⟩ := h
  exact (axisMoment_join du df dg he).trans
    (group_moment hν hm ha hb df dg hf hg hh hd hd' h₁ h₂ hs)

theorem pairFit.full_moment (h : pairFit ν m u a b H)
    (hν : ν.real Set.univ = 2 * π) (hm : 0 < m) (du : Profile ν u) (hr : Integrable ρ ν)
    (hu : (∫ z, u z ∂ν) = ↑(m + 1 : ℕ)) (hρ : (∫ z, ρ z ∂ν) = ↑(m + 1 : ℕ))
    (hp : 0 ≤ p) (hc : ∀ᵐ z ∂ν, (1 - p) * u z ≤ ρ z)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hd : 0 < d) (hd' : d ≤ 1)
    (h₁ : ‖pole (-south d) a‖ ≤ 1 / 2) (h₂ : ‖pole (south d) b‖ ≤ 1 / 2) (hs : 0 < s) :
    axisMoment ν ρ ≤ H / s + 8 * ((m : ℝ) + 1) * exp (4 * s) * d +
      4 * ((m : ℝ) + 1) * p := by
  have ht := axisMoment_conditional du hr hu hρ hp hc
  push_cast at ht
  exact ht.trans (by gcongr; exact h.moment hν hm du ha hb hd hd' h₁ h₂ hs)
end Thermal.Stability.Rate
