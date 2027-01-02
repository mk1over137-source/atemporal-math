/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateGroupMain

@[expose] public section

/-!
# The deficit ignores null changes in the intensity
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} {n : ℕ} {γ p : ℝ} {P : (Fin n → Circle) → ℝ}
    {u v ρ : Circle → ℝ} {E : Set (Fin n → Circle)}

theorem deficit_intensity (γ : ℝ) (P : (Fin n → Circle) → ℝ) (h : u =ᵐ[ν] v) :
    deficit ν γ P u = deficit ν γ P v := by
  have hp : circlePotential ν u = circlePotential ν v := by
    funext z
    apply integral_congr_ae
    filter_upwards [h] with y hy
    rw [hy]
  have he : (∫ z, u z * log (u z) ∂ν) = ∫ z, v z * log (v z) ∂ν := by
    apply integral_congr_ae
    filter_upwards [h] with y hy
    rw [hy]
  have hw : (∫ z, u z * circlePotential ν u z ∂ν) = ∫ z, v z * circlePotential ν v z ∂ν := by
    apply integral_congr_ae
    filter_upwards [h] with y hy
    rw [hy, hp]
  unfold deficit
  rw [he, hw]

theorem pairFit.change (h : u =ᵐ[ν] v) {m : ℕ} {a b : ℂ} {H : ℝ}
    (fit : pairFit ν m u a b H) : pairFit ν m v a b H := by
  obtain ⟨f, g, df, dg, hf, hg, eq, he⟩ := fit
  exact ⟨f, g, df, dg, hf, hg, h.symm.trans eq, he⟩

end Thermal.Stability.Rate
