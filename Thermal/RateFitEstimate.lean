/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateFitMass

@[expose] public section

/-!
# A common displacement bound for all positive integer masses
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {α a : ℂ} {u : Circle → ℝ} {n : ℕ}

theorem fit_half (hν : ν.real Set.univ = 2 * π) (hn : 0 < n)
    (hα : ‖α‖ < 1) (ha : ‖a‖ < 1) (hu : Integrable u ν)
    (hx : (∫ z, |u z - n * poissonP α z| ∂ν) ≤ 1 / 4)
    (hy : (∫ z, |u z - n * poissonP a z| ∂ν) ^ 2 ≤
      4 * n * relative ν u (fun z => n * poissonP a z))
    (hr : relative ν u (fun z => n * poissonP a z) ≤ 1 / 64) :
    ‖pole α a‖ ≤ 1 / 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have he : (∫ z, |u z - n * poissonP a z| ∂ν) ≤ (n : ℝ) / 4 := by
    apply le_of_sq_le_sq _ (by positivity)
    refine hy.trans ?_
    have h := mul_le_mul_of_nonneg_left hr (show 0 ≤ 4 * (n : ℝ) by positivity)
    nlinarith only [h, mul_le_mul_of_nonneg_left hn' hp.le]
  apply le_of_mul_le_mul_left _ hp
  refine (shifted_distance_via hν hα ha n hp.le hu).trans ?_
  linarith only [hx, he, hn']

end Thermal.Stability.Rate
