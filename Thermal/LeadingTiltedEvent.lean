/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTiltedPower

@[expose] public section

/-!
# Separating exceptional angular density from exceptional occupation
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {s : Circle → ℝ}
  {a γ x D ε K : ℝ} {E : Set (Fin (m + 1) → Circle)}

/-- Mass under the unit-exponent density without angular normalization of the cost. -/
def unitMass (ν : Measure Circle) (m : ℕ) (x : ℝ) (E : Set (Fin (m + 1) → Circle)) :=
  ∫ y in E, unitW ν m x y ∂configBase ν (m + 1)

theorem unitMass_nn (ν : Measure Circle) (m : ℕ) (x : ℝ) (E : Set (Fin (m + 1) → Circle)) :
    0 ≤ unitMass ν m x E := integral_nonneg (unitW_nonneg ν m x)

theorem tilted_product_bound (d : Profile ν s) (hx : 0 ≤ x) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (hE : MeasurableSet E) (h : ∀ y, balancedW ν m γ x s y ≤
      D * unitW ν m x y + ε * ∏ i, s (y i)) :
    (∫ y in E, balancedW ν m γ x s y ∂configBase ν (m + 1)) ≤
      D * unitMass ν m x E + ε * ∫ y in E, (∏ i, s (y i)) ∂configBase ν (m + 1) := by
  have hi := balancedW_int m hx hγ hg d.meas d.nn d.mass
  have ht := (unitW_int ν m hx).const_mul D
  have hp : Integrable (fun y => ∏ i, s (y i)) (configBase ν (m + 1)) :=
    Integrable.fintype_prod (fun _ => d.mass)
  have hk := hp.const_mul ε
  refine (setIntegral_mono_on hi.integrableOn (ht.add hk).integrableOn hE
    (fun y _ => h y)).trans_eq ?_
  rw [integral_add' ht.integrableOn hk.integrableOn, integral_const_mul, integral_const_mul]
  rfl

theorem tilt_restrict (d : Profile ν s) (hx : 0 ≤ x) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (hE : MeasurableSet E) {U : Set Circle} (hU : MeasurableSet U)
    (hk : 1 ≤ K) (hs : ∀ z ∉ U, s z ≤ K * balancedPool m x z) :
    ∃ B : Set (Fin (m + 1) → Circle), MeasurableSet B ∧ B ⊆ E ∧
      (∀ y ∈ B, ∃ i, y i ∈ U) ∧
      (∫ y in E, balancedW ν m γ x s y ∂configBase ν (m + 1)) ≤
        K ^ (m + 1) * (∫ y in E, balancedW ν m γ x (balancedPool m x) y ∂configBase ν (m + 1)) +
        ∫ y in B, balancedW ν m γ x s y ∂configBase ν (m + 1) := by
  let B := E ∩ ⋃ i : Fin (m + 1), (fun y : Fin (m + 1) → Circle => y i) ⁻¹' U
  have hm : MeasurableSet B := hE.inter (MeasurableSet.iUnion fun i => (measurable_pi_apply i) hU)
  have hb : B ⊆ E := inter_subset_left
  refine ⟨B, hm, hb, fun y hy => mem_iUnion.mp hy.2, ?_⟩
  have hi := balancedW_int m hx hγ hg d.meas d.nn d.mass
  have r := balanced_profile ν m hx
  have hj := (balancedW_int m hx hγ hg r.meas r.nn r.mass).const_mul (K ^ (m + 1))
  rw [← sub_le_iff_le_add, ← setIntegral_sdiff hm hi.integrableOn hb, ← integral_const_mul]
  refine (setIntegral_mono_on hi.integrableOn hj.integrableOn (hE.diff hm) ?_).trans
    (setIntegral_mono_set hj.integrableOn (ae_of_all _ fun y =>
      mul_nonneg (pow_nonneg (zero_le_one.trans hk) _) (balancedW_nn _ _ _ _ r.nn y))
      (ae_of_all _ fun _ h => h.1))
  exact fun y hy => pointwise_tilt hk hx hγ hg d.nn fun i =>
    hs _ fun hu => hy.2 ⟨hy.1, mem_iUnion.mpr ⟨i, hu⟩⟩

end Thermal.Stability.Rate.Leading
