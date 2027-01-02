/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateExtraFactor

@[expose] public section

/-!
# Integrating the rescaled remainder

Take T=d+w. The normalization remains positive at w=0 and the variable
part has integral at most one.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} [IsFiniteMeasure ν] {d w : ℝ} {e : Circle → ℝ}

/-- Linear upper envelope for the normalized remainder. -/
def remainder (K T : ℝ) (e : Circle → ℝ) (z : Circle) : ℝ := 1 + K + e z / T

theorem remainder_int (K T : ℝ) (hi : Integrable e ν) :
    Integrable (remainder K T e) ν :=
  (integrable_const _).add (hi.div_const _)

theorem remainder_mass (hν : ν.real Set.univ = 2 * π) (K : ℝ) (hd : 0 < d)
    (hw : 0 ≤ w) (hi : Integrable e ν) (he : (∫ z, e z ∂ν) ≤ w) :
    (∫ z, remainder K (d + w) e z ∂ν) ≤ 2 * π * (1 + K) + 1 := by
  have ht : 0 < d + w := by positivity
  unfold remainder
  rw [integral_add (integrable_const _) (hi.div_const _), integral_const, integral_div,
    hν, smul_eq_mul]
  exact add_le_add le_rfl ((div_le_iff₀ ht).mpr (by linarith))

theorem poissonPower_int {b : ℂ} (hb : ‖b‖ < 1) (δ : ℝ) :
    Integrable (fun z => poissonP b z ^ δ) ν := by
  have hc := (poissonP_continuous hb).rpow_const
    (p := δ) fun z => Or.inl (poissonP_pos hb z).ne'
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end Thermal.Stability.Rate
