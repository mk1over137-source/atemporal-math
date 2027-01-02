/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingWindow

@[expose] public section

/-!
# Mass above an arbitrary multiplicative enlargement of the fitted intensity
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {K : ℝ}

theorem tilt_gap_pos (h : 1 < K) : 0 < K * log K - K + 1 := by
  have hp := zero_lt_one.trans h
  have hs := sqrt_gap_le hp.le zero_lt_one
  rw [div_one, sqrt_one] at hs
  exact (sq_pos_of_pos (sub_pos.mpr (by simpa using sqrt_lt_sqrt zero_le_one h))).trans_le hs

private theorem above_tilt {u σ ρ p : ℝ} (hk : 1 < K) (hu : 0 ≤ u) (hs : 0 < σ)
    (he : K * σ ≤ ρ) (hp : 0 ≤ p) :
    (K * log K - K + 1) * ρ ≤
      K * ((u * log (u / σ) - u + σ) + log K * (ρ - (1 - p) * u)) := by
  have hk' := zero_lt_one.trans hk
  have h := linear_entropy hu hs hk'
  linarith only [mul_le_mul_of_nonneg_left h hk'.le,
    mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hk.le),
    mul_nonneg (mul_pos hk' (log_pos hk)).le (mul_nonneg hp hu)]

variable {ν : Measure Circle} {u ρ σ : Circle → ℝ} {p N : ℝ}

/-- No regularity of the excess set other than measurability is required. -/
theorem mass_on_excess (hk : 1 < K) (d : Profile ν u) (hr : Integrable ρ ν)
    (hc : Continuous σ) (hs : ∀ z, 0 < σ z) (hi : Integrable σ ν)
    (hu : (∫ z, u z ∂ν) = N) (hρ : (∫ z, ρ z ∂ν) = N) (hσ : (∫ z, σ z ∂ν) = N)
    (hp : 0 ≤ p) (h : ∀ᵐ z ∂ν, (1 - p) * u z ≤ ρ z)
    {U : Set Circle} (hm : MeasurableSet U) (he : ∀ z ∈ U, K * σ z ≤ ρ z) :
    (K * log K - K + 1) * (∫ z in U, ρ z ∂ν) ≤ K * (relative ν u σ + log K * (N * p)) := by
  have h₀ := (relative_integrable d hc hs).sub' d.mass
  have h₁ : Integrable (fun z => u z * log (u z / σ z) - u z + σ z) ν := h₀.add hi
  have h₂ := hr.sub' (d.mass.const_mul (1 - p))
  have hj := h₁.add (h₂.const_mul (log K))
  rw [← integral_const_mul]
  refine (setIntegral_mono_on (hr.const_mul _).integrableOn (hj.const_mul K).integrableOn hm
    (fun z hz => above_tilt hk (d.nn z) (hs z) (he z hz) hp)).trans ?_
  refine (setIntegral_le_integral (hj.const_mul K) ?_).trans ?_
  · filter_upwards [h] with z hz
    exact mul_nonneg (zero_le_one.trans hk.le) (add_nonneg
      ((sq_nonneg _).trans (sqrt_gap_le (d.nn z) (hs z)))
      (mul_nonneg (log_pos hk).le (sub_nonneg.mpr hz)))
  rw [integral_const_mul, integral_add' h₁ (h₂.const_mul _), integral_add h₀ hi,
    integral_sub (relative_integrable d hc hs) d.mass, integral_const_mul, integral_sub hr
      (d.mass.const_mul _), integral_const_mul, hu, hρ, hσ]
  unfold relative
  exact le_of_eq (by ring)

end Thermal.Stability.Rate.Leading
