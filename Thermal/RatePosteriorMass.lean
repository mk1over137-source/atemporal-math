/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RatePosteriorData

@[expose] public section

/-!
# A joint union bound from the summed density
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem someIn_le {ν : Measure Circle} {n : ℕ}
    {Q : (Fin n → Circle) → ℝ} {u : Circle → ℝ} (hn : 0 < n) (du : CircleData ν Q u)
    {A : Set Circle} (hA : MeasurableSet A) :
    (∫ x in someIn n A, Q x ∂configBase ν n) ≤ ∫ z in A, u z ∂ν := by
  have hi := Integrable.of_integral_ne_zero (du.h1.trans_ne one_ne_zero)
  have hm : intensity ν Q = law ν u := du.hm
  apply (ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg hA fun z _ => du.h0 z)).mp
  rw [← law_apply_real du.hp hi (measurable_someIn n hA),
    ← law_apply_real du.h0 (du.density_integrable hn) hA, ← hm]
  refine (measure_iUnion_le _).trans ?_
  rw [tsum_fintype, intensity, sum_apply]
  exact le_of_eq (Finset.sum_congr rfl fun i _ =>
    (Measure.map_apply (measurable_pi_apply i) hA).symm)
end Thermal.Stability.Rate
