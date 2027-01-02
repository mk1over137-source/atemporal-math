/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateFrameMass

@[expose] public section

/-!
# Reference bounds from two frames with matching separation
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem pairFit.pool_bounds {ν : Measure Circle} [ν.IsHaarMeasure]
    {a b α β : ℂ} {m : ℕ} {u ρ : Circle → ℝ} {H p x : ℝ}
    (h : pairFit ν m u a b H) (hν : ν.real Set.univ = 2 * π) (hm : 0 < m)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hH : H ≤ 1 / 64)
    (du : Profile ν u) (dr : Profile ν ρ) (hu : (∫ z, u z ∂ν) = ↑(m + 1 : ℕ))
    (hr : (∫ z, ρ z ∂ν) = ↑(m + 1 : ℕ)) (hz : (∫ z, ρ z • (z : ℂ) ∂ν) = 0)
    (hp : 0 ≤ p) (hq : 2 * (m + 1 : ℝ) * p ≤ 1 / 8)
    (hc : ∀ᵐ z ∂ν, (1 - p) * u z ≤ ρ z)
    (hx : 0 ≤ x) (hα : ‖α‖ < 1) (hβ : ‖β‖ < 1)
    (h₁ : ‖pole (-south (width x)) α‖ ≤ 1 / 2) (h₂ : ‖pole (south (width x)) β‖ ≤ 1 / 2)
    (he : separation a b = separation α β) :
    pairing ν (pool m a b) (pool m a b) ≤ x + poolLoss m ∧
    (∀ z, |circlePotential ν (pool m a b) z| ≤ (m + 1 : ℝ) * (x + log 32768)) ∧
    (∀ᵐ z ∂ν, |circlePotential ν u z - circlePotential ν (pool m a b) z| ≤ fitCost ν m) := by
  have hd : width x ≤ 1 := exp_le_one_iff.mpr (by linarith only [hx])
  have ht := fitted_separation (exp_pos _) hd hα hβ h₁ h₂
  rw [← he] at ht
  have hmass := h.centre_bound hν hm ha hb hH du dr hu hr hz hp hq hc
  exact ⟨centred_pool_energy hν hm ha hb hmass ht, centred_pool_potential hν hm hx ha hb hmass ht,
    h.potential hν hm ha hb (by linarith only [hH])⟩
end Thermal.Stability.Rate
