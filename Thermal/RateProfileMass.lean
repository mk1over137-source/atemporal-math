/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateProductLaw

@[expose] public section

/-!
# Bounding the unrestricted factors

The weighted arithmetic mean bounds the geometric mean. For a fixed
number of particles this coarse estimate is sufficient.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {γ : ℝ} {a : ℂ} {s : Circle → ℝ}

theorem tilted_le_add (hγ : 0 ≤ γ) (hg : γ ≤ 1) (hs : ∀ z, 0 ≤ s z) (ha : ‖a‖ < 1)
    (z : Circle) :
    tilted γ s a z ≤ poissonP a z + s z := by
  have h := (poissonP_pos ha z).le
  refine (geom_mean_le_arith_mean2_weighted hγ (sub_nonneg.mpr hg) h (hs z)
    (by ring)).trans ?_
  exact add_le_add (mul_le_of_le_one_left h hg) (mul_le_of_le_one_left (hs z) (by linarith))

variable {ν : Measure Circle} [ν.IsHaarMeasure]

theorem tilted_integrable (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (hm : Measurable s) (hs : ∀ z, 0 ≤ s z) (hi : Integrable s ν) (ha : ‖a‖ < 1) :
    Integrable (tilted γ s a) ν := by
  have ht : Measurable (tilted γ s a) :=
    ((poissonP_continuous ha).measurable.pow_const γ).mul (hm.pow_const (1 - γ))
  refine ((poissonP_int (ν := ν) ha).add hi).mono' ht.aestronglyMeasurable ?_
  exact ae_of_all _ fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (tilted_nonneg γ hs ha z)]
    exact tilted_le_add hγ hg hs ha z

theorem tilted_mass_le (hν : ν.real Set.univ = 2 * π) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (hm : Measurable s) (hs : ∀ z, 0 ≤ s z) (hi : Integrable s ν) (ha : ‖a‖ < 1) :
    (∫ z, tilted γ s a z ∂ν) ≤ 1 + ∫ z, s z ∂ν := by
  have hp := poissonP_int (ν := ν) ha
  refine (integral_mono (tilted_integrable hγ hg hm hs hi ha) (hp.add hi)
    (tilted_le_add hγ hg hs ha)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add hp hi, poissonP_mass ν hν ha]

end Thermal.Stability.Rate
