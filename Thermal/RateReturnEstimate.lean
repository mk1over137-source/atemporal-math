/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateReturnBound

@[expose] public section

/-!
# Transfer from a reference profile to the original density
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem energy_from_reference {ν : Measure Circle} [ν.IsHaarMeasure]
    {ρ u v σ : Circle → ℝ} {N x p A K R : ℝ}
    (du : Profile ν u) (dv : Profile ν v) (ds : Profile ν σ) (dr : Profile ν ρ)
    (hu : (∫ z, u z ∂ν) = N) (hv : (∫ z, v z ∂ν) = N) (hs : (∫ z, σ z ∂ν) = N)
    (hm : ρ = mix p u v) (hp : 0 ≤ p) (hq : p ≤ 1 / 2) (hx : 0 ≤ x)
    (hN : 0 ≤ N) (ha : 0 ≤ A) (hk : 0 ≤ K) (hr : 0 ≤ R)
    (hD : p ^ 2 * differenceEnergy ν v u ≤ p * R)
    (he : pairing ν σ σ ≤ x + A)
    (hl : ∀ z, |circlePotential ν σ z| ≤ N * (x + log 32768))
    (hf : ∀ᵐ z ∂ν, |circlePotential ν u z - circlePotential ν σ z| ≤ K) :
    pairing ν ρ ρ ≤ x + returnCost N A K R * (1 + p * x) := by
  have hj : 0 < log 32768 := log_pos (by norm_num)
  rw [original_expansion du dv dr hm, returnCost]
  refine energy_recombine hx hp hq (by positivity) (by positivity) (by positivity) hr ?_ ?_ hD
  · linarith only [reference_energy du ds hu hs hf, he]
  · linarith only [reference_cross du ds dv hv hf hl]
end Thermal.Stability.Rate
