/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCutIntegral

@[expose] public section

/-!
# Integrability before fixing a radius

Use the distance factor from averaging to handle arbitrary finite
measures, even when a particular cut could have infinite interaction.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable (μ : Measure Circle) [IsFiniteMeasure μ]

theorem axis_pair_int :
    Integrable (fun z : Circle × Circle => 8 * (axisCost z.1 + axisCost z.2)) (μ.prod μ) := by
  have h : Integrable axisCost μ :=
    axisCost_continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact ((h.comp_fst μ).add (h.comp_snd μ)).const_mul _

theorem axis_pair_average :
    (∫ z : Circle × Circle, 8 * (axisCost z.1 + axisCost z.2) ∂μ.prod μ) =
    16 * μ.real Set.univ * ∫ z, axisCost z ∂μ := by
  have h : Integrable axisCost μ :=
    axisCost_continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_const_mul, integral_add (h.comp_fst μ) (h.comp_snd μ),
    integral_fun_fst, integral_fun_snd, smul_eq_mul]
  ring

theorem crossAt_joint_int :
    Integrable (fun z : (Circle × Circle) × ℝ => crossAt z.2 z.1) ((μ.prod μ).prod cutBase) := by
  refine (integrable_prod_iff crossAt_measurable.aestronglyMeasurable).mpr
    ⟨ae_of_all _ crossAt_integrable, ?_⟩
  simp only [Real.norm_eq_abs, abs_of_nonneg (crossAt_nonneg _ _)]
  have ht := crossAt_measurable.stronglyMeasurable.integral_prod_right' (ν := cutBase)
  refine (axis_pair_int μ).mono' ht.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  change ‖∫ t, crossAt t z ∂cutBase‖ ≤ _
  rw [Real.norm_of_nonneg (integral_nonneg (fun t => crossAt_nonneg t z))]
  exact pair_average z.1 z.2
end Thermal.Stability.Rate
