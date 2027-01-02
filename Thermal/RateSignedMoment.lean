/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSignedIdentity

@[expose] public section

/-!
# Odd moments control the expected imbalance
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Cutoff

variable {ν : Measure Circle} {v : Circle → ℝ}

theorem odd_mass_error (hi : Integrable v ν) (hn : ∀ z, 0 ≤ v z)
    {k : ℕ} (hk : Odd (k + 1)) {t τ : ℝ} (hl : 3 / 4 ≤ t) (hu : t ≤ 5 / 4) (hτ : 0 < τ) :
    |((k : ℝ) + 1) * (circleModes ν v k).re -
      (2 * localMass ν v t 1 - ∫ z, v z ∂ν)| ≤
        τ * (∫ z, v z ∂ν) + (8 * ((k : ℝ) + 1) ^ 2 / τ) * axisMoment ν v := by
  obtain ⟨hp, ep⟩ := real_mode_integral hi k
  obtain ⟨hs, es⟩ := cutSign_integral hi t
  let C := 8 * ((k : ℝ) + 1) ^ 2 / τ
  rw [← ep, ← es, ← integral_sub hp hs]
  refine (abs_integral_le_integral_abs).trans ?_
  have e : (∫ z, τ * v z + C * (axisCost z * v z) ∂ν) =
      τ * (∫ z, v z ∂ν) + C * axisMoment ν v := by
    rw [integral_add (hi.const_mul τ) ((axisCost_int hi).const_mul C), integral_const_mul,
      integral_const_mul, axisMoment]
  refine le_trans ?_ e.le
  refine integral_mono (hp.sub hs).abs ((hi.const_mul τ).add ((axisCost_int hi).const_mul C)) ?_
  intro z
  change |v z * ((z : ℂ) ^ (k + 1)).re - v z * cutSign t z| ≤ τ * v z + C * (axisCost z * v z)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hn z)]
  have h := cutSign_error hk hl hu hτ z
  rw [Nat.cast_succ] at h
  exact (mul_le_mul_of_nonneg_left h (hn z)).trans_eq (by unfold C; ring)
end Thermal.Stability.Rate
