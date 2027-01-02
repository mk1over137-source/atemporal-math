/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCutMoment

@[expose] public section

/-!
# Choosing a good radius off a null set

Take the average over the interval of length one half. Requiring
integrability at the selected radius excludes a spurious zero integral.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable (μ : Measure Circle) [IsFiniteMeasure μ]

theorem crossAt_average :
    (∫ t, ∫ z, crossAt t z ∂μ.prod μ ∂cutBase) ≤
      16 * μ.real Set.univ * ∫ z, axisCost z ∂μ := by
  have h := crossAt_joint_int μ
  have he := integral_integral_swap (f := fun z t => crossAt t z) h
  rw [← he, ← axis_pair_average]
  exact integral_mono h.integral_prod_left (axis_pair_int μ) fun z => pair_average z.1 z.2

theorem select_cut (P : ℝ → Prop) (hp : ∀ᵐ t ∂cutBase, P t) :
    ∃ t : ℝ, 3 / 4 ≤ t ∧ t ≤ 5 / 4 ∧ P t ∧ Integrable (crossAt t) (μ.prod μ) ∧
      (∫ z, crossAt t z ∂μ.prod μ) ≤ 32 * μ.real Set.univ * ∫ z, axisCost z ∂μ := by
  have h := crossAt_joint_int μ
  have hm : cutBase ≠ 0 := by
    intro hz
    have hh := cutBase_mass
    rw [hz] at hh
    norm_num at hh
  have ha : ∀ᵐ t ∂cutBase, t ∈ Set.Icc (3 / 4 : ℝ) (5 / 4) ∧ P t ∧
      Integrable (crossAt t) (μ.prod μ) :=
    (ae_restrict_mem measurableSet_Icc).and (hp.and h.prod_left_ae)
  obtain ⟨t, ht, hb⟩ := exists_notMem_null_le_average hm h.integral_prod_right (ae_iff.mp ha)
  obtain ⟨⟨hl, hr⟩, ht', hi⟩ := not_not.mp ht
  refine ⟨t, hl, hr, ht', hi, hb.trans ?_⟩
  rw [average_eq, cutBase_mass, smul_eq_mul]
  change (1 / 2 : ℝ)⁻¹ * (∫ t, ∫ z, crossAt t z ∂μ.prod μ ∂cutBase) ≤ _
  linarith only [crossAt_average μ]
end Thermal.Stability.Rate
