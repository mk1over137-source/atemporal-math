/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateDefectData

@[expose] public section

/-!
# The unlabelled moment of a conditional law

Only domination and equality of masses are needed. In particular
no entropy estimate on the discarded law enters.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} {ρ u f g : Circle → ℝ} {N p : ℝ}

theorem axisMoment_join (d : Profile ν u) (df : Profile ν f) (dg : Profile ν g)
    (he : ∀ᵐ z ∂ν, u z = f z + g z) :
    axisMoment ν u ≤ chordMoment ν 1 f + chordMoment ν (-1) g := by
  have h := chordMoment_int 1 df.mass
  have h' := chordMoment_int (-1) dg.mass
  unfold axisMoment chordMoment
  rw [← integral_add h h']
  refine integral_mono_ae (axisCost_int d.mass) (h.add h') ?_
  filter_upwards [he] with z hz
  change axisCost z * u z ≤ _
  rw [hz, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (df.nn z))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (dg.nn z))

theorem axisMoment_conditional (d : Profile ν u) (dr : Integrable ρ ν)
    (hu : (∫ z, u z ∂ν) = N) (hr : (∫ z, ρ z ∂ν) = N)
    (hp : 0 ≤ p) (hc : ∀ᵐ z ∂ν, (1 - p) * u z ≤ ρ z) :
    axisMoment ν ρ ≤ axisMoment ν u + 4 * N * p := by
  have h := (d.mass.const_mul 4).sub' (axisCost_int d.mass)
  have h' := (dr.const_mul 4).sub' (axisCost_int dr)
  have he : ∀ᵐ z ∂ν, (1 - p) * (4 * u z - axisCost z * u z) ≤
      4 * ρ z - axisCost z * ρ z := by
    filter_upwards [hc] with z hz
    linarith only [mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr (axisCost_le z))]
  have ht := integral_mono_ae (h.const_mul _) h' he
  rw [integral_const_mul, integral_sub (d.mass.const_mul _) (axisCost_int d.mass),
    integral_sub (dr.const_mul _) (axisCost_int dr), integral_const_mul, integral_const_mul, hu, hr] at ht
  have hg := mul_nonneg hp (axisMoment_nonneg d)
  unfold axisMoment at hg ⊢
  linarith only [ht, hg]
end Thermal.Stability.Rate
