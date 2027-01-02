/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.EqualDiskMap
public import Thermal.CayleyEnergy

@[expose] public section

/-!
# Product change of variables on the circle
-/

open MeasureTheory Real Set Filter Topology
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Mobius

variable {a : ℂ} {n : ℕ}

/-- Product Jacobian of the coordinatewise disk automorphism. -/
def jac (a : ℂ) (x : Fin n → Circle) := ∏ i, K a (x i)

/-- The disk automorphism applied to all particles. -/
def shifts (ha : ‖a‖ < 1) (x : Fin n → Circle) := shift ha ∘ x

theorem jac_pos (ha : ‖a‖ < 1) (x : Fin n → Circle) : 0 < jac a x :=
  Finset.prod_pos fun _ _ => K_pos ha _

theorem log_jac (ha : ‖a‖ < 1) (x : Fin n → Circle) :
    log (jac a x) = ∑ i, log (K a (x i)) :=
  Real.log_prod fun _ _ => (K_pos ha _).ne'

theorem jac_continuous (ha : ‖a‖ < 1) : Continuous (jac (n := n) a) :=
  continuous_finsetProd _ fun i _ => (K_continuous ha).comp (continuous_apply i)

theorem shifts_continuous (ha : ‖a‖ < 1) : Continuous (shifts (n := n) ha) :=
  continuous_pi fun i => (shift_continuous ha).comp (continuous_apply i)

variable (ν : Measure Circle) [ν.IsHaarMeasure]

omit [ν.IsHaarMeasure] in
private theorem pi_jac [IsFiniteMeasure ν] (ha : ‖a‖ < 1) :
    Measure.pi (fun _ : Fin n => ν.withDensity fun x => ENNReal.ofReal (K a x)) =
    (Measure.pi fun _ : Fin n => ν).withDensity (fun x => ENNReal.ofReal (jac a x)) := by
  let := finite_kernel ν ha
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  have hi (i : Fin n) : Integrable (K a) (ν.restrict (s i)) := (K_int ν ha).restrict
  have h (i : Fin n) : (ν.withDensity fun x => ENNReal.ofReal (K a x)) (s i) =
      ENNReal.ofReal (∫ x in s i, K a x ∂ν) := by
    rw [withDensity_apply _ (hs i)]
    exact (ofReal_integral_eq_lintegral_ofReal (hi i) (ae_of_all _ fun x => (K_pos ha x).le)).symm
  have ht : Integrable (jac a) (Measure.pi fun i => ν.restrict (s i)) :=
    Integrable.fintype_prod (f := fun _ => K a) hi
  rw [← ofReal_integral_eq_lintegral_ofReal ht (ae_of_all _ fun x => (jac_pos ha x).le)]
  simp only [h, jac, integral_fintype_prod_eq_prod]
  exact ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg fun x => (K_pos ha x).le

/-- Change of variables on the full configuration space. -/
theorem configuration (ha : ‖a‖ < 1) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    Cayley.Jacobian μ μ (shifts ha) (jac a) := by
  refine ⟨(shifts_continuous ha).measurable, (jac_continuous ha).measurable, jac_pos ha, ?_⟩
  rw [← pi_jac ν ha]
  let := finite_kernel ν ha
  have h := Measure.pi_map_pi (μ := fun _ : Fin n =>
    ν.withDensity fun x => ENNReal.ofReal (K a x)) (f := fun _ => shift ha)
    (fun _ => (shift_continuous ha).measurable.aemeasurable)
  simpa only [map_kernel] using! h

end Thermal.Mobius
