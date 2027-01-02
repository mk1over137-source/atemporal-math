/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSplitData

@[expose] public section

/-!
# An integrable majorant for the entropy of one section

The factor depending on the base mass will only be used to
establish integrability. The comparison of both blocks is exact.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {f : Y → ℝ}

theorem section_entropy [IsFiniteMeasure ν] (hn : ∀ y, 0 ≤ f y) (hi : Integrable f ν)
    (he : Integrable (fun y => f y * log (f y)) ν) :
    let r := ∫ y, f y ∂ν
    r * log r ≤ (∫ y, f y * log (f y) ∂ν) + (ν.real Set.univ - 1) * r := by
  intro r
  have hr : 0 ≤ r := integral_nonneg hn
  rcases hr.eq_or_lt with hz | hp
  · have h := (integral_eq_zero_iff_of_nonneg hn hi).mp hz.symm
    have hw : (∫ y, f y * log (f y) ∂ν) = 0 := by
      refine (integral_congr_ae (g := fun _ => (0 : ℝ)) ?_).trans (integral_zero _ _)
      filter_upwards [h] with y hy
      simp [hy]
    simp [← hz, hw]
  have hc := hi.mul_const (log r)
  have hk : Integrable (fun _ => r) ν := integrable_const _
  have hl : ∀ y, f y * log r + f y - r ≤ f y * log (f y) := by
    intro y
    simpa using linear_entropy (hn y) one_pos hp
  have ht := integral_mono ((hc.add hi).sub hk) he hl
  rw [integral_sub' (hc.add hi) hk, integral_add' hc hi, integral_const,
    smul_eq_mul, integral_mul_const] at ht
  change r * log r + r - ν.real Set.univ * r ≤ _ at ht
  linarith only [ht]
end Thermal.Stability.Rate
