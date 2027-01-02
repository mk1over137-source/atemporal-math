/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateReturnLaw

@[expose] public section

/-!
# The original quadratic expansion and its two reference estimates
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {u v ρ σ : Circle → ℝ} {N L : ℝ}

theorem original_expansion {p : ℝ} (du : Profile ν u) (dv : Profile ν v)
    (dr : Profile ν ρ) (hr : ρ = mix p u v) :
    pairing ν ρ ρ = (1 - 2 * p) * pairing ν u u + 2 * p * pairing ν v u +
      p ^ 2 * differenceEnergy ν v u := by
  subst ρ
  have he := energy_balance p du dv dr
  unfold differenceEnergy at he ⊢
  linarith only [he]

theorem reference_energy (du : Profile ν u) (ds : Profile ν σ)
    (hu : (∫ z, u z ∂ν) = N) (hs : (∫ z, σ z ∂ν) = N)
    (h : ∀ᵐ z ∂ν, |circlePotential ν u z - circlePotential ν σ z| ≤ L) :
    pairing ν u u ≤ pairing ν σ σ + 2 * N * L := by
  have hl := (abs_le.mp (pairing_change du ds du h)).2
  have hr := (abs_le.mp (pairing_change du ds ds h)).2
  rw [hu, pairing_comm du ds] at hl
  rw [hs] at hr
  linarith only [hl, hr]

theorem reference_cross {K : ℝ} (du : Profile ν u) (ds : Profile ν σ)
    (dv : Profile ν v) (hv : (∫ z, v z ∂ν) = N)
    (h : ∀ᵐ z ∂ν, |circlePotential ν u z - circlePotential ν σ z| ≤ L)
    (hs : ∀ z, |circlePotential ν σ z| ≤ K) :
    pairing ν v u ≤ N * (K + L) := by
  have hl := (abs_le.mp (pairing_change du ds dv h)).2
  have hr : pairing ν v σ ≤ N * K := by
    rw [← hv, ← integral_mul_const]
    exact integral_mono (dv.pair_integrable ds) (dv.mass.mul_const K)
      (fun z => mul_le_mul_of_nonneg_left ((abs_le.mp (hs z)).2) (dv.nn z))
  rw [hv] at hl
  linarith only [hl, hr]
end Thermal.Stability.Rate
