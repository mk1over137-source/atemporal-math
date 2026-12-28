/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Assisted by OpenAI Codex.
-/
import Thermal.Packet
import Thermal.CayleyTransfer
import Mathlib.Probability.Independence.Basic

/-!
# Independent labeled particles

The product density gives the prescribed one- and two-coordinate laws.
The entropy and interaction formulas then follow by integrating against
those pushforwards, including the zero sets of the component densities.
-/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

noncomputable section

namespace Thermal.Packet

variable {n : ℕ} {f : Fin n → ℝ → ℝ}

/-- Ordered density with one independent particle from each component. -/
def joint (f : Fin n → ℝ → ℝ) (x : Fin n → ℝ) : ℝ := ∏ i, f i (x i)

private def component (f : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (f x))

private theorem probability {g : ℝ → ℝ} (h : UnitLaw g) :
    IsProbabilityMeasure (component g) := by
  constructor
  rw [component, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h.int (ae_of_all _ h.pos), h.mass, ENNReal.ofReal_one]

private theorem joint_meas (h : ∀ i, UnitLaw (f i)) : Measurable (joint f) :=
  Finset.measurable_prod _ fun i _ => (h i).meas.comp (measurable_pi_apply i)

private theorem joint_nonneg (h : ∀ i, UnitLaw (f i)) (x : Fin n → ℝ) :
    0 ≤ joint f x :=
  Finset.prod_nonneg fun i _ => (h i).pos _

private theorem joint_map (h : ∀ i, UnitLaw (f i)) :
    (Measure.pi fun _ : Fin n => (volume : Measure ℝ)).withDensity
      (fun x => ENNReal.ofReal (joint f x)) = Measure.pi (fun i => component (f i)) := by
  have (i : Fin n) : IsProbabilityMeasure (component (f i)) := probability (h i)
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  have hi (i : Fin n) : Integrable (f i) (volume.restrict (s i)) := (h i).int.restrict
  have he (i : Fin n) : component (f i) (s i) = ENNReal.ofReal (∫ x in s i, f i x) := by
    rw [component, withDensity_apply _ (hs i)]
    exact (ofReal_integral_eq_lintegral_ofReal (hi i) (ae_of_all _ (h i).pos)).symm
  have ht : Integrable (joint f) (Measure.pi fun i => volume.restrict (s i)) :=
    Integrable.fintype_prod (f := f) hi
  rw [← ofReal_integral_eq_lintegral_ofReal ht (ae_of_all _ (joint_nonneg h))]
  simp only [he, joint, integral_fintype_prod_eq_prod]
  exact ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (h i).pos

private theorem weighted_pull {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {p : X → ℝ} {q : Y → ℝ} {u : X → Y} {g : Y → ℝ}
    (hp : Measurable p) (hp' : ∀ x, 0 ≤ p x)
    (hq : Measurable q) (hq' : ∀ y, 0 ≤ q y)
    (hu : Measurable u)
    (hm : (μ.withDensity fun x => ENNReal.ofReal (p x)).map u =
      ν.withDensity fun y => ENNReal.ofReal (q y))
    (hg : Measurable g) (hi : Integrable (fun y => q y * g y) ν) :
    Integrable (fun x => p x * g (u x)) μ ∧
      (∫ x, p x * g (u x) ∂μ) = ∫ y, q y * g y ∂ν := by
  have h : Integrable g (ν.withDensity fun y => ENNReal.ofReal (q y)) := by
    rw [integrable_withDensity_iff_integrable_smul' hq.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simpa only [ENNReal.toReal_ofReal (hq' _), smul_eq_mul] using hi
  rw [← hm, integrable_map_measure hg.aestronglyMeasurable hu.aemeasurable,
    integrable_withDensity_iff_integrable_smul' hp.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h
  have e := integral_map (μ := μ.withDensity fun x => ENNReal.ofReal (p x))
    hu.aemeasurable hg.aestronglyMeasurable
  rw [hm, integral_withDensity_eq_integral_toReal_smul hq.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at e
  simpa only [Function.comp_apply, ENNReal.toReal_ofReal (hp' _),
    ENNReal.toReal_ofReal (hq' _), smul_eq_mul] using And.intro h e.symm

private theorem eval_map (h : ∀ i, UnitLaw (f i)) (i : Fin n) :
    ((Measure.pi fun _ : Fin n => (volume : Measure ℝ)).withDensity
      (fun x => ENNReal.ofReal (joint f x))).map (fun x => x i) = component (f i) := by
  have (i : Fin n) : IsProbabilityMeasure (component (f i)) := probability (h i)
  rw [joint_map h]
  exact (measurePreserving_eval _ i).map_eq

private theorem joint_marginal (h : ∀ i, UnitLaw (f i)) :
    HasSummedMarginal (Measure.pi fun _ : Fin n => volume) volume (joint f) (fun x => ∑ i, f i x) := by
  unfold HasSummedMarginal
  simp_rw [eval_map h]
  ext s hs
  rw [sum_apply, withDensity_apply _ hs]
  simp only [component, withDensity_apply _ hs,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => (h i).pos _)]
  exact (lintegral_finsetSum _ fun i _ => (h i).meas.ennreal_ofReal).symm

private theorem pair_map (h : ∀ i, UnitLaw (f i)) {i j : Fin n} (hij : i ≠ j) :
    ((Measure.pi fun _ : Fin n => (volume : Measure ℝ)).withDensity
      (fun x => ENNReal.ofReal (joint f x))).map (fun x => (x i, x j)) =
      volume.withDensity (fun z : ℝ × ℝ => ENNReal.ofReal (f i z.1 * f j z.2)) := by
  let ν := fun i => component (f i)
  have (i : Fin n) : IsProbabilityMeasure (ν i) := probability (h i)
  have hi : IndepFun (fun x => x i) (fun x => x j) (Measure.pi ν) :=
    (iIndepFun_pi (μ := ν) (X := fun _ => id) (fun _ => aemeasurable_id)).indepFun hij
  rw [joint_map h, hi.map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply j).aemeasurable, (measurePreserving_eval ν i).map_eq,
    (measurePreserving_eval ν j).map_eq]
  unfold ν component
  rw [prod_withDensity (h i).meas.ennreal_ofReal (h j).meas.ennreal_ofReal,
    Measure.volume_eq_prod]
  simp_rw [ENNReal.ofReal_mul ((h i).pos _)]

private theorem entropy_terms (h : ∀ i, UnitLaw (f i)) (i : Fin n) :
    let μ := Measure.pi fun _ : Fin n => (volume : Measure ℝ)
    Integrable (fun x => joint f x * log (f i (x i))) μ ∧
      (∫ x, joint f x * log (f i (x i)) ∂μ) = entropy (f i) :=
  weighted_pull (μ := Measure.pi fun _ : Fin n => (volume : Measure ℝ))
    (ν := volume) (p := joint f) (q := f i) (u := fun x => x i) (g := fun y => log (f i y))
    (joint_meas h) (joint_nonneg h) (h i).meas (h i).pos
    (measurable_pi_apply i) (eval_map h i) (measurable_log.comp (h i).meas) (h i).ent

private theorem pair_terms (h : ∀ i, UnitLaw (f i)) {i j : Fin n} (hij : i ≠ j)
    (hc : Integrable (cross (f i) (f j))) :
    let μ := Measure.pi fun _ : Fin n => (volume : Measure ℝ)
    Integrable (fun x => joint f x * -log |x i - x j|) μ ∧
      (∫ x, joint f x * -log |x i - x j| ∂μ) = energy (f i) (f j) :=
  weighted_pull (μ := Measure.pi fun _ : Fin n => (volume : Measure ℝ))
    (ν := (volume : Measure (ℝ × ℝ))) (p := joint f) (q := fun z => f i z.1 * f j z.2)
    (u := fun x => (x i, x j)) (joint_meas h) (joint_nonneg h)
    (((h i).meas.comp measurable_fst).mul ((h j).meas.comp measurable_snd))
    (fun z => mul_nonneg ((h i).pos _) ((h j).pos _))
    ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) (pair_map h hij)
    (g := fun z : ℝ × ℝ => -log |z.1 - z.2|) (by fun_prop) hc

private theorem entropy_product (h : ∀ i, UnitLaw (f i)) :
    let μ := Measure.pi fun _ : Fin n => (volume : Measure ℝ)
    Integrable (fun x => joint f x * log (joint f x)) μ ∧
      (∫ x, joint f x * log (joint f x) ∂μ) = ∑ i, entropy (f i) := by
  have he (x : Fin n → ℝ) :
      joint f x * log (joint f x) = ∑ i, joint f x * log (f i (x i)) := by
    rw [← Finset.mul_sum]
    by_cases hx : joint f x = 0
    · simp [hx]
    · exact congrArg (joint f x * ·) (log_prod fun i hi =>
        fun e => hx (Finset.prod_eq_zero hi e))
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => (entropy_terms h i).1), ?_⟩
  rw [integral_finsetSum _ (fun i _ => (entropy_terms h i).1)]
  exact Finset.sum_congr rfl fun i _ => (entropy_terms h i).2

private theorem energy_product (h : ∀ i, UnitLaw (f i))
    (hc : ∀ i j, Integrable (cross (f i) (f j))) :
    let μ := Measure.pi fun _ : Fin n => (volume : Measure ℝ)
    Integrable (fun x => joint f x * pairSum x) μ ∧
      2 * (∫ x, joint f x * pairSum x ∂μ) =
        ∑ i, ∑ j ∈ Finset.univ.erase i, energy (f i) (f j) := by
  let μ := Measure.pi fun _ : Fin n => (volume : Measure ℝ)
  let T := fun (i j : Fin n) (x : Fin n → ℝ) => joint f x * -log |x i - x j|
  have he (x : Fin n → ℝ) :
      2 * (joint f x * pairSum x) = ∑ i, ∑ j ∈ Finset.univ.erase i, T i j x := by
    rw [mul_left_comm, ← Cayley.ordered_sum]
    simp only [Real.dist_eq, Finset.mul_sum, T]
  have hi (i : Fin n) (j) (hj : j ∈ Finset.univ.erase i) : Integrable (T i j) μ :=
    (pair_terms h (Finset.ne_of_mem_erase hj).symm (hc i j)).1
  have hr (i : Fin n) : Integrable (fun x => ∑ j ∈ Finset.univ.erase i, T i j x) μ :=
    integrable_finsetSum _ (hi i)
  constructor
  · refine ((integrable_finsetSum Finset.univ (fun i _ => hr i)).div_const 2).congr
      (ae_of_all _ fun x => ?_)
    dsimp only
    rw [← he]
    ring
  · rw [← integral_const_mul]
    simp_rw [he]
    rw [integral_finsetSum _ (fun i _ => hr i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (hi i)]
    exact Finset.sum_congr rfl fun j hj => (pair_terms h (Finset.ne_of_mem_erase hj).symm (hc i j)).2

/-- The marginal, entropy and energy of the independent labeled product. -/
theorem product (h : ∀ i, UnitLaw (f i))
    (hc : ∀ i j, Integrable (cross (f i) (f j))) :
    let μ := Measure.pi fun _ : Fin n => (volume : Measure ℝ)
    Measurable (joint f) ∧ (∀ x, 0 ≤ joint f x) ∧ (∫ x, joint f x ∂μ) = 1 ∧
    HasSummedMarginal μ volume (joint f) (fun x => ∑ i, f i x) ∧
    Integrable (fun x => joint f x * log (joint f x)) μ ∧
    Integrable (fun x => joint f x * pairSum x) μ ∧
    (∫ x, joint f x * log (joint f x) ∂μ) = ∑ i, entropy (f i) ∧
    2 * (∫ x, joint f x * pairSum x ∂μ) =
      ∑ i, ∑ j ∈ Finset.univ.erase i, energy (f i) (f j) := by
  obtain ⟨hJ, eJ⟩ := entropy_product h
  obtain ⟨hH, eH⟩ := energy_product h hc
  refine ⟨joint_meas h, joint_nonneg h, ?_, joint_marginal h, hJ, hH, eJ, eH⟩
  simp only [joint, integral_fintype_prod_eq_prod, (h _).mass, Finset.prod_const_one]

end Thermal.Packet
