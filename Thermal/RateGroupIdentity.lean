/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateGroupIntegral

@[expose] public section

/-!
# Combine two estimates on potential differences

An almost everywhere equality of profiles suffices for linearity
of the potential at almost every evaluation point.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {u v f g r s : Circle → ℝ} {A B : ℝ}

theorem potential_sum (df : Profile ν f) (dg : Profile ν g)
    (he : ∀ᵐ z ∂ν, u z = f z + g z) :
    ∀ᵐ x ∂ν, circlePotential ν u x = circlePotential ν f x + circlePotential ν g x := by
  filter_upwards [(Cutoff.potential_mean df.meas df.mass).2.2,
    (Cutoff.potential_mean dg.meas dg.mass).2.2] with x hf hg
  unfold circlePotential
  rw [← integral_add hf hg]
  apply integral_congr_ae
  filter_upwards [he] with y hy
  rw [hy, add_mul]

theorem potential_join (df : Profile ν f) (dg : Profile ν g)
    (dr : Profile ν r) (ds : Profile ν s) (he : ∀ᵐ z ∂ν, u z = f z + g z)
    (he' : ∀ᵐ z ∂ν, v z = r z + s z)
    (hf : ∀ᵐ z ∂ν, |circlePotential ν f z - circlePotential ν r z| ≤ A)
    (hg : ∀ᵐ z ∂ν, |circlePotential ν g z - circlePotential ν s z| ≤ B) :
    ∀ᵐ z ∂ν, |circlePotential ν u z - circlePotential ν v z| ≤ A + B := by
  filter_upwards [potential_sum df dg he, potential_sum dr ds he', hf, hg]
    with x hx hy h₁ h₂
  rw [hx, hy, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

end Thermal.Stability.Rate
