/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEventMass

@[expose] public section

/-!
# Restricting two opposite Poisson densities
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem nominal_bounds {ν : Measure Circle} [ν.IsHaarMeasure] (m : ℕ) {d t : ℝ}
    {ρ u : Circle → ℝ} (hν : ν.real Set.univ = 2 * π) (hd : 0 < d) (hd' : d ≤ 1)
    (ht : 3 / 4 ≤ t) (ht' : t ≤ 5 / 4) (hu : Integrable u ν) (hr : Integrable ρ ν) :
    let I := Metric.ball (1 : Circle) t
    let J := poolError ν m d ρ
    let B := (∫ z, |u z - ρ z| ∂ν) + J + 4 * (m + 1 : ℝ) * d
    axisMoment ν ρ ≤ 4 * J + 2 * (m + 1 : ℝ) * d ∧
      (∫ z, |I.indicator u z - poissonP (-south d) z| ∂ν) ≤ B ∧
      (∫ z, |Iᶜ.indicator u z - m * poissonP (south d) z| ∂ν) ≤ B := by
  have hb := south_interior hd hd'
  have ha : ‖-south d‖ < 1 := by rwa [norm_neg]
  have df := poissonP_int (ν := ν) ha
  have dg := (poissonP_int (ν := ν) hb).const_mul (m : ℝ)
  have hf := fun z => (poissonP_pos ha z).le
  have hg := fun z => mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (poissonP_pos hb z).le
  have h := axis_comparison hr df dg hf hg
  have k := spill_integral ht ht' hu hr df dg hf hg
  dsimp only at k ⊢
  rw [nominal_moments m hν hd hd'] at h k
  rw [show 2 * (2 * (m + 1 : ℝ) * d) = 4 * (m + 1 : ℝ) * d by ring] at k
  unfold poolError
  simp_rw [pool_eq]
  exact ⟨h, k⟩
end Thermal.Stability.Rate
