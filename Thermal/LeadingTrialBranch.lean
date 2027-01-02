/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTrialSlack

@[expose] public section

/-!
# Integration of a narrow branch with the exact summed coefficients
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} {m n : ℕ} {x γ δ : ℝ}

/-- The singleton carries the m-fold penalty. The negative group carries one
copy for each of its m labels. -/
def branchCharge (δ : ℝ) (i : Fin (m + 1)) (y : Fin (m + 1) → Circle) : ℝ :=
  capPenalty m δ 1 (y i) + ∑ j, capPenalty 1 δ (-1) (others i y j)

private theorem coord_penalty {μ : Measure (Fin n → Circle)} [IsFiniteMeasure μ]
    {a : ℂ} (ha : ‖a‖ < 1) (i : Fin n) (k : ℕ) (δ : ℝ) (c : Circle)
    (he : μ.map (fun y => y i) = law ν (poissonP a)) :
    Integrable (fun y => capPenalty k δ c (y i)) μ ∧
      (∫ y, capPenalty k δ c (y i) ∂μ) =
        ∫ z, poissonP a z * capPenalty k δ c z ∂ν := by
  have hm : Measurable (fun y : Fin n → Circle => y i) := measurable_pi_apply i
  have hi := capPenalty_integrable (μ := μ.map fun y => y i) k δ c
  refine ⟨hi.comp_measurable hm, ?_⟩
  rw [← integral_map hm.aemeasurable hi.aestronglyMeasurable, he,
    integral_law ν (poissonP_continuous ha).measurable (fun z => (poissonP_pos ha z).le)]
  rfl

variable [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
include hν

theorem branchCharge_mean (hx : 0 ≤ x) (hb : ‖-poleAt x‖ < 1) (hγ : 0 ≤ γ)
    (δ : ℝ) (i : Fin (m + 1)) :
    let μ := law (configBase ν (m + 1)) (joint i (poleAt x) hb γ)
    Integrable (branchCharge δ i) μ ∧
      (∫ y, branchCharge δ i y ∂μ) = ∫ z, capCharge m x δ z ∂ν := by
  intro μ
  have ha := poleAt_internal hx
  let _ : IsProbabilityMeasure μ := joint_probability ν hν i ha hb hγ
  obtain ⟨h₁, e₁⟩ := coord_penalty (μ := μ) ha i m δ 1 (joint_first ν hν i ha hb hγ)
  have h₂ (j : Fin m) := coord_penalty (μ := μ) hb (i.succAbove j) 1 δ (-1)
    (joint_other ν hν i j ha hb hγ)
  have h₃ (j : Fin m) : Integrable (fun y => capPenalty 1 δ (-1) (others i y j)) μ :=
    (h₂ j).1
  have e₃ (j : Fin m) : (∫ y, capPenalty 1 δ (-1) (others i y j) ∂μ) =
      ∫ z, poissonP (-poleAt x) z * capPenalty 1 δ (-1) z ∂ν := (h₂ j).2
  have hi := integrable_finsetSum Finset.univ fun j _ => h₃ j
  refine ⟨h₁.add hi, ?_⟩
  have hA := compact_mul_int (poissonP_continuous ha) (capPenalty_integrable (μ := ν) m δ 1)
  have hC := compact_mul_int (poissonP_continuous hb) (capPenalty_integrable (μ := ν) 1 δ (-1))
  unfold branchCharge capCharge balancedA balancedC
  simp_rw [mul_assoc (m : ℝ)]
  rw [integral_add h₁ hi, e₁, integral_finsetSum _ (fun j _ => h₃ j),
    integral_add hA (hC.const_mul _), integral_const_mul]
  simp_rw [e₃, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem narrowKept_mean (hx : 0 ≤ x) (hw : width x ≤ 1 / 2)
    (hb : ‖-poleAt x‖ < 1) (hγ : 0 ≤ γ) (hδ : δ ≤ 1) (i : Fin (m + 1)) :
    1 - coreSlack ν m x δ ≤
      ∫ y, joint i (poleAt x) hb γ y * narrowKept δ i y ∂configBase ν (m + 1) := by
  let μ := law (configBase ν (m + 1)) (joint i (poleAt x) hb γ)
  have ha := poleAt_internal hx
  let _ : IsProbabilityMeasure μ := joint_probability ν hν i ha hb hγ
  obtain ⟨hi, he⟩ := branchCharge_mean hν hx hb hγ δ i
  have hj := ((coreFactor_continuous i).integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)).indicator (narrowCap_measurable δ i)
  have hl := integral_mono ((integrable_const (μ := μ) 1).sub' hi) hj (narrowKept_lower δ i)
  rw [integral_sub (integrable_const _) hi, integral_const, probReal_univ,
    one_smul, he] at hl
  refine (sub_le_sub_left (capCharge_mass m hx hw hδ) _).trans (hl.trans_eq ?_)
  exact integral_law _ (joint_continuous i ha hb hγ).measurable (joint_nonneg i ha hb γ)
    (narrowKept δ i)

end Thermal.Stability.Rate.Leading
