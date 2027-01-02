/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateFitMoment

@[expose] public section

/-!
# The best single pole for a centred intensity

Compare its entropy in each disk frame with the entropy in the
original frame. The density derivative uses the full Poisson kernel.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius

variable {n : ℕ} {a : ℂ} {ν : Measure Circle} [ν.IsHaarMeasure] {u : Circle → ℝ}

theorem relative_gap (hn : 0 < n) (ha : ‖a‖ < 1) (d : Profile ν u)
    (hm : (∫ z, u z ∂ν) = n) :
    relative ν u (fun z => n * poissonP a z) =
      marginal ν n u - ∫ z, u z * log (K a z) ∂ν := by
  have h := ((point_change ν ha).entropy (measurable_movedDensity ha d.meas)
    (pull_density ha u) d.ent (log_K_integrable ha d.mass)).2
  rw [relative_fit hn ha d hm, marginal, marginal, h]
  ring

theorem centred_minimizes (hn : 0 < n) (ha : ‖a‖ < 1) (d : Profile ν u)
    (hm : (∫ z, u z ∂ν) = n) (hz : (∫ z, u z • (z : ℂ) ∂ν) = 0) :
    marginal ν n u ≤ relative ν u (fun z => n * poissonP a z) := by
  rw [relative_gap hn ha d hm]
  linarith only [mean_log_nonpos d hz ha]

end Thermal.Stability.Rate
