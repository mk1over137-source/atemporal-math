/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateBalanceIdentity

@[expose] public section

/-!
# Variation from the retained mass alone
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} {u ρ : Circle → ℝ} {p M : ℝ}

theorem retention_distance (hu : Integrable u ν) (hr : Integrable ρ ν) (hn : ∀ z, 0 ≤ u z)
    (hm : (∫ z, u z ∂ν) = M) (hm' : (∫ z, ρ z ∂ν) = M) (hp : 0 ≤ p)
    (hc : ∀ᵐ z ∂ν, (1 - p) * u z ≤ ρ z) :
    (∫ z, |u z - ρ z| ∂ν) ≤ 2 * M * p := by
  have hb : ∀ᵐ z ∂ν, |u z - ρ z| ≤ (2 * p - 1) * u z + ρ z := by
    filter_upwards [hc] with z hz
    rw [abs_le]
    constructor
    · linarith only [mul_nonneg hp (hn z)]
    · linarith only [hz]
  have h := integral_mono_ae (hu.sub hr).abs ((hu.const_mul _).add hr) hb
  simp only [Pi.add_apply, Pi.sub_apply] at h
  rw [integral_add (hu.const_mul _) hr, integral_const_mul, hm, hm'] at h
  exact h.trans_eq (by ring)

end Thermal.Stability.Rate
