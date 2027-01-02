/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateAngle

@[expose] public section

/-!
# A singleton and an ensemble on the remaining labels

Choosing the singleton coordinate commutes with passing to product
probability measures. There is no independence assumption within the
remaining ensemble.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius Set

variable {m : ℕ} {γ : ℝ} {a b : ℂ}

/-- Other coordinates in increasing label order. -/
def others (i : Fin (m + 1)) (x : Fin (m + 1) → Circle) : Fin m → Circle :=
  fun j => x (i.succAbove j)

theorem others_continuous (i : Fin (m + 1)) : Continuous (others i) :=
  continuous_pi fun j => continuous_apply (i.succAbove j)

/-- Singleton with parameter a, group with parameter b. -/
def joint (i : Fin (m + 1)) (a : ℂ) (hb : ‖b‖ < 1) (γ : ℝ)
    (x : Fin (m + 1) → Circle) : ℝ :=
  poissonP a (x i) * ensembleAt m γ hb (others i x)

theorem joint_continuous (i : Fin (m + 1)) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hγ : 0 ≤ γ) :
    Continuous (joint i a hb γ) :=
  ((poissonP_continuous ha).comp (continuous_apply i)).mul
    ((ensembleAt_continuous m hγ hb).comp (others_continuous i))

theorem joint_nonneg (i : Fin (m + 1)) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (γ : ℝ)
    (x : Fin (m + 1) → Circle) : 0 ≤ joint i a hb γ x :=
  mul_nonneg (poissonP_pos ha _).le (ensembleAt_nonneg γ hb _)

variable (ν : Measure Circle)

theorem product_law [SigmaFinite ν] (i : Fin (m + 1)) {f : Circle → ℝ}
    {g : (Fin m → Circle) → ℝ} (hf : Measurable f) (hp : ∀ z, 0 ≤ f z) (hg : Measurable g) :
    (law (Measure.pi (fun _ => ν)) (fun x => f (x i) * g (others i x))).map
      (fun x => (x i, others i x)) = (law ν f).prod (law (Measure.pi fun _ => ν) g) := by
  let μ := Measure.pi (fun _ : Fin m => ν)
  let T := fun x : Fin (m + 1) → Circle => (x i, others i x)
  have hT : MeasurePreserving T (Measure.pi (fun _ => ν)) (ν.prod μ) :=
    measurePreserving_piFinSuccAbove (α := fun _ => Circle) (fun _ => ν) i
  have hJ : Cayley.Jacobian (Measure.pi fun _ => ν) (ν.prod μ) T (fun _ => 1) := by
    refine ⟨hT.measurable, measurable_const, fun _ => one_pos, ?_⟩
    simp only [ENNReal.ofReal_one]
    exact (congrArg (Measure.map T) withDensity_one).trans hT.map_eq
  let q := fun t : Circle × (Fin m → Circle) => f t.1 * g t.2
  have hq : Measurable q := (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  change (law _ (q ∘ T)).map T = _
  rw [law, hJ.density_map (hq.comp hT.measurable) hq (fun _ => one_mul _)]
  unfold law
  rw [prod_withDensity hf.ennreal_ofReal hg.ennreal_ofReal]
  exact withDensity_congr_ae (ae_of_all _ fun t => ENNReal.ofReal_mul (hp t.1))

variable [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)

theorem joint_split (i : Fin (m + 1)) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hγ : 0 ≤ γ) :
    (law (Measure.pi (fun _ => ν)) (joint i a hb γ)).map (fun x => (x i, others i x)) =
      (law ν (poissonP a)).prod (law (Measure.pi fun _ => ν) (ensembleAt m γ hb)) :=
  product_law ν i (poissonP_continuous ha).measurable (fun z => (poissonP_pos ha z).le)
    (ensembleAt_continuous m hγ hb).measurable

include hν

theorem joint_probability (i : Fin (m + 1)) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hγ : 0 ≤ γ) :
    IsProbabilityMeasure (law (Measure.pi fun _ => ν) (joint i a hb γ)) := by
  let _ := poissonP_probability ν hν ha
  let _ := ensembleAt_probability ν hν m hγ hb
  have ht := (measurable_pi_apply i).prodMk (others_continuous i).measurable
  apply (Measure.isProbabilityMeasure_map_iff ht.aemeasurable).mp
  rw [joint_split ν i ha hb hγ]
  infer_instance

theorem joint_mass (i : Fin (m + 1)) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hγ : 0 ≤ γ) :
    (∫ x, joint i a hb γ x ∂Measure.pi (fun _ => ν)) = 1 := by
  let _ := joint_probability ν hν i ha hb hγ
  have hi := (joint_continuous i ha hb hγ).integrable_of_hasCompactSupport
    (μ := Measure.pi fun _ => ν) (HasCompactSupport.of_compactSpace _)
  rw [← law_mass (joint_nonneg i ha hb γ) hi, Measure.real, measure_univ, ENNReal.toReal_one]

theorem joint_first (i : Fin (m + 1)) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hγ : 0 ≤ γ) :
    coord ν (joint i a hb γ) i = law ν (poissonP a) := by
  let _ := ensembleAt_probability ν hν m hγ hb
  have h := congrArg (Measure.map Prod.fst) (joint_split ν i ha hb hγ)
  rw [Measure.map_map measurable_fst
    ((measurable_pi_apply i).prodMk (others_continuous i).measurable),
    Measure.map_fst_prod, measure_univ, one_smul] at h
  exact h

theorem joint_others (i : Fin (m + 1)) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hγ : 0 ≤ γ) :
    (law (Measure.pi (fun _ => ν)) (joint i a hb γ)).map (others i) =
      law (Measure.pi (fun _ => ν)) (ensembleAt m γ hb) := by
  let _ := poissonP_probability ν hν ha
  let _ := ensembleAt_probability ν hν m hγ hb
  have h := congrArg (Measure.map Prod.snd) (joint_split ν i ha hb hγ)
  rw [Measure.map_map measurable_snd
    ((measurable_pi_apply i).prodMk (others_continuous i).measurable),
    Measure.map_snd_prod, measure_univ, one_smul] at h
  exact h

theorem joint_other (i : Fin (m + 1)) (j : Fin m)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hγ : 0 ≤ γ) :
    coord ν (joint i a hb γ) (i.succAbove j) = law ν (poissonP b) := by
  have h := ensembleAt_projection ν hν hγ hb j
  rw [← joint_others ν hν i ha hb hγ,
    Measure.map_map (measurable_pi_apply j) (others_continuous i).measurable] at h
  exact h

/-- Each remaining coordinate is independent of the singleton under this law. -/
theorem joint_pair (i : Fin (m + 1)) (j : Fin m)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hγ : 0 ≤ γ) :
    (law (Measure.pi (fun _ => ν)) (joint i a hb γ)).map (fun x => (x i, x (i.succAbove j))) =
      (law ν (poissonP a)).prod (law ν (poissonP b)) := by
  let _ := ensembleAt_probability ν hν m hγ hb
  have he := Measure.map_prod_map (law ν (poissonP a))
    (law (Measure.pi (fun _ => ν)) (ensembleAt m γ hb)) measurable_id (measurable_pi_apply j)
  rw [Measure.map_id, ensembleAt_projection ν hν hγ hb j, ← joint_split ν i ha hb hγ,
    Measure.map_map (measurable_id.prodMap (measurable_pi_apply j))
      ((measurable_pi_apply i).prodMk (others_continuous i).measurable)] at he
  exact he.symm

end Thermal.Stability.Rate
