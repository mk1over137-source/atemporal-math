/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateOccupationLaw

@[expose] public section

/-!
# The independent interaction of two summed densities

Prove product integrability before using the iterated potential formula.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {u v : Circle → ℝ}

theorem crossLog_mean (a : Profile ν u) (b : Profile ν v) :
    Integrable (fun z : Circle × Circle => crossLog z.1 z.2) ((law ν u).prod (law ν v)) ∧
      (∫ z, crossLog z.1 z.2 ∂(law ν u).prod (law ν v)) =
        (∫ x, u x ∂ν) * ((∫ x, v x ∂ν) * log 2) + pairing ν u v := by
  let _ : IsFiniteMeasure (law ν u) :=
    isFiniteMeasure_withDensity_ofReal a.mass.hasFiniteIntegral
  let _ : IsFiniteMeasure (law ν v) :=
    isFiniteMeasure_withDensity_ofReal b.mass.hasFiniteIntegral
  have hm : Measurable (fun z : Circle × Circle => crossLog z.1 z.2) := by
    unfold crossLog
    fun_prop
  have h : ∀ᵐ x ∂law ν u, Integrable (fun y => -log (dist x y)) (law ν v) := by
    apply (ae_withDensity_iff (μ := ν) a.meas.ennreal_ofReal).mpr
    filter_upwards [(Cutoff.potential_mean b.meas b.mass).2.2] with x hx _
    exact (integrable_law b.meas b.nn).mpr hx
  let c := (∫ x, v x ∂ν) * log 2
  have he : (fun x => ∫ y, crossLog x y ∂law ν v) =ᵐ[law ν u]
      fun x => c + circlePotential ν v x := by
    filter_upwards [h] with x hx
    simp only [crossLog, sub_eq_add_neg]
    rw [integral_add (integrable_const _) hx, integral_const, law_mass b.nn b.mass,
      integral_law _ b.meas b.nn]
    rfl
  have hi := (integrable_law (g := circlePotential ν v) a.meas a.nn).mpr (a.pair_integrable b)
  have ht : Integrable (fun z : Circle × Circle => crossLog z.1 z.2)
      ((law ν u).prod (law ν v)) := by
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    constructor
    · filter_upwards [h] with x hx
      simp only [crossLog, sub_eq_add_neg]
      exact (integrable_const (log 2)).add hx
    simp only [Real.norm_eq_abs, abs_of_nonneg (crossLog_nonneg _ _)]
    exact ((integrable_const c).add hi).congr he.symm
  refine ⟨ht, ?_⟩
  rw [integral_prod _ ht, integral_congr_ae he, integral_add (integrable_const c) hi,
    integral_const, law_mass a.nn a.mass, integral_law _ a.meas a.nn]
  rfl
end Thermal.Stability.Rate
