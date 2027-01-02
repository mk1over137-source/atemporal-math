/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateRelativeMap

@[expose] public section

/-!
# Entropy of a Poisson intensity
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius
open scoped ComplexConjugate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {n : ℕ} {γ : ℝ} {a : ℂ}

theorem shifted_marginal (hν : ν.real Set.univ = 2 * π) (hn : 0 < n)
    (ha : ‖a‖ < 1) {P : (Fin n → Circle) → ℝ}
    (d : CircleData ν P (fun z => n * poissonP a z)) :
    marginal ν n (fun z => n * poissonP a z) = n * (-log (1 - ‖a‖ ^ 2)) := by
  rw [← relative_uniform hn (profile_of_law hn d) d.mass_eq, relative]
  have hc : 0 < (n : ℝ) := by positivity
  have h (z : Circle) : n * poissonP a z * log (n * poissonP a z / (n / (2 * π))) =
      n / (2 * π) * (K a z * log (K a z)) := by
    rw [show n * poissonP a z / (n / (2 * π)) = K a z by unfold poissonP; field_simp]
    unfold poissonP
    ring
  simp_rw [h]
  rw [integral_const_mul, kernel_entropy ν ha, hν]
  field_simp

end Thermal.Stability.Rate
