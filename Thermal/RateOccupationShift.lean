/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateOccupationMass

@[expose] public section

/-!
# Removing the constant shift from the independent interaction
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {u v : Circle → ℝ}

theorem unshifted_mean (a : Profile ν u) (b : Profile ν v) :
    Integrable (fun z : Circle × Circle => -log (dist z.1 z.2)) ((law ν u).prod (law ν v)) ∧
      (∫ z, -log (dist z.1 z.2) ∂(law ν u).prod (law ν v)) = pairing ν u v := by
  let _ : IsFiniteMeasure (law ν u) :=
    isFiniteMeasure_withDensity_ofReal a.mass.hasFiniteIntegral
  let _ : IsFiniteMeasure (law ν v) :=
    isFiniteMeasure_withDensity_ofReal b.mass.hasFiniteIntegral
  obtain ⟨hi, -⟩ := crossLog_mean a b
  have hj : Integrable (fun z : Circle × Circle => -log (dist z.1 z.2))
      ((law ν u).prod (law ν v)) := by
    refine (hi.sub (integrable_const (log 2))).congr (ae_of_all _ fun z => ?_)
    change crossLog z.1 z.2 - log 2 = -log (dist z.1 z.2)
    unfold crossLog
    ring
  refine ⟨hj, ?_⟩
  rw [integral_prod _ hj, integral_law _ a.meas a.nn]
  simp only [integral_law _ b.meas b.nn, smul_eq_mul]
  rfl
end Thermal.Stability.Rate
