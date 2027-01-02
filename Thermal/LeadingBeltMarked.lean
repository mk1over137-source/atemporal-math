/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingBeltMass

@[expose] public section

/-!
# The single-coordinate integral on the marked label
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading.Belt

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {x γ δ : ℝ}
  {s : Circle → ℝ}

/-- Comparison factor restricted to the marked belt. -/
def markWeight (i l : Fin (m + 1)) (γ x δ : ℝ) (s : Circle → ℝ) : Circle → ℝ :=
  (beltG δ).indicator (ratio i l γ x s)

/-- Reference integral after replacing every unmarked factor by one. -/
def oneMass (ν : Measure Circle) (i l : Fin (m + 1)) (γ x δ : ℝ) (s : Circle → ℝ) : ℝ :=
  ∫ z, base i l x z * markWeight i l γ x δ s z ∂ν

theorem mark_nonneg (i l : Fin (m + 1)) (hm : 0 < m) (hx : 0 ≤ x) (hs : ∀ z, 0 ≤ s z)
    (γ δ : ℝ) (z : Circle) : 0 ≤ markWeight i l γ x δ s z :=
  Set.indicator_nonneg (fun w _ => ratio_nonneg i l hm hx hs γ w) _

theorem ratio_meas (i l : Fin (m + 1)) (hx : 0 ≤ x) (hM : Measurable s) (γ : ℝ) :
    Measurable (ratio i l γ x s) := by
  have ha : Measurable (balancedA x) := (poissonP_continuous (poleAt_internal hx)).measurable
  have hc : Measurable (balancedC m x) := measurable_const.mul
    (poissonP_continuous (by rw [norm_neg]; exact poleAt_internal hx)).measurable
  have hi : Measurable (intensityAt i l x) := by
    unfold intensityAt
    split <;> assumption
  exact (hM.div hi).pow_const _

theorem mark_meas (i l : Fin (m + 1)) (hx : 0 ≤ x) (hM : Measurable s) (γ δ : ℝ) :
    Measurable (markWeight i l γ x δ s) :=
  (ratio_meas i l hx hM γ).indicator (closed_belt δ).measurableSet

theorem ratio_int (i l : Fin (m + 1)) (hm : 0 < m) (hx : 0 ≤ x)
    (hγ : 0 ≤ γ) (hg : γ ≤ 1) (hM : Measurable s) (hs : ∀ z, 0 ≤ s z) (hi : Integrable s ν) :
    Integrable (fun z => base i l x z * ratio i l γ x s z) ν := by
  refine ((base_int ν i l hx).add hi).mono'
    (((base_cont i l hx).measurable.mul (ratio_meas i l hx hM γ)).aestronglyMeasurable)
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (base_pos i l hx z).le (ratio_nonneg i l hm hx hs γ z))]
  exact (ratio_cost i l hm hx hγ hg hs z).2

theorem mark_identity (i l : Fin (m + 1)) (γ x δ : ℝ) (s : Circle → ℝ) :
    (fun z => base i l x z * markWeight i l γ x δ s z) =
      (beltG δ).indicator (fun z => base i l x z * ratio i l γ x s z) := by
  funext z
  by_cases hz : z ∈ beltG δ <;> simp [markWeight, hz]

theorem mark_int (i l : Fin (m + 1)) (hm : 0 < m) (hx : 0 ≤ x)
    (hγ : 0 ≤ γ) (hg : γ ≤ 1) (hM : Measurable s) (hs : ∀ z, 0 ≤ s z) (hi : Integrable s ν)
    (δ : ℝ) :
    Integrable (fun z => base i l x z * markWeight i l γ x δ s z) ν := by
  rw [mark_identity]
  exact (ratio_int i l hm hx hγ hg hM hs hi).indicator (closed_belt δ).measurableSet

theorem oneMass_bound (hν : ν.real univ = 2 * π)
    (i l : Fin (m + 1)) (hm : 0 < m) (hx : 0 ≤ x) (hδ : 0 < δ)
    (hγ : 0 ≤ γ) (hg : γ ≤ 1) (hM : Measurable s) (hs : ∀ z, 0 ≤ s z) (hi : Integrable s ν)
    {C : ℝ} (hC : (∫ z in beltG δ, s z ∂ν) ≤ C * width x) :
    oneMass ν i l γ x δ s ≤ ((δ ^ 2)⁻¹ * (2 * (m + 1 : ℝ)) + C) * width x := by
  have hB : (∫ z in beltG δ, base i l x z ∂ν) ≤ (δ ^ 2)⁻¹ * (2 * (m + 1 : ℝ) * width x) := by
    rw [← tail_mass hν m hx, ← integral_const_mul]
    refine (setIntegral_mono_on (base_int ν i l hx).integrableOn
      ((tail_int ν m hx).const_mul _).integrableOn (closed_belt δ).measurableSet ?_).trans
      (setIntegral_le_integral ((tail_int ν m hx).const_mul _)
        (ae_of_all _ fun z => mul_nonneg (by positivity) (tail_nonneg m hx z)))
    intro z hz
    exact base_far hm hx hδ (by unfold signAt; split; exact (belt_dist hz).1; exact (belt_dist hz).2)
  unfold oneMass
  rw [mark_identity, integral_indicator (closed_belt δ).measurableSet, add_mul, mul_assoc]
  refine (integral_mono (ratio_int i l hm hx hγ hg hM hs hi).integrableOn
    ((base_int ν i l hx).add hi).integrableOn (fun z => (ratio_cost i l hm hx hγ hg hs z).2)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (base_int ν i l hx).integrableOn hi.integrableOn]
  exact add_le_add hB hC

private theorem collapse_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (γ : ℝ) :
    a * (b / a) ^ (1 - γ) = a ^ γ * b ^ (1 - γ) := by
  rw [Real.div_rpow hb ha.le, Real.rpow_sub ha, Real.rpow_one]
  field_simp

private theorem sum_marked (i : Fin (m + 1)) (hm : 0 < m) (hx : 0 ≤ x) (γ : ℝ)
    (hs : ∀ z, 0 ≤ s z) (z : Circle) :
    ∑ l, base i l x z * ratio i l γ x s z =
      (balancedA x z ^ γ + balancedC m x z ^ γ) * s z ^ (1 - γ) := by
  have ha : 0 < balancedA x z := poissonP_pos (poleAt_internal hx) z
  have hc : 0 < balancedC m x z :=
    mul_pos (Nat.cast_pos.mpr hm) (poissonP_pos (by rw [norm_neg]; exact poleAt_internal hx) z)
  have hd : base i i x z * ratio i i γ x s z = balancedA x z ^ γ * s z ^ (1 - γ) := by
    rw [← collapse_ratio ha (hs z), base, ratio, intensityAt, labelled, ite_eq_left rfl,
      ite_eq_left rfl]
    rfl
  rw [Fin.sum_univ_succAbove _ i, hd, add_mul, ← collapse_ratio hc (hs z)]
  congr 1
  simp only [base, ratio, intensityAt, labelled, ite_eq_right (Fin.succAbove_ne _ _),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc]
  rfl

/-- For each choice of singleton label the sum over possible marks is
exactly the one-point approximation. The heavy multiplicity cancels. -/
theorem sum_oneMass (i : Fin (m + 1)) (hm : 0 < m) (hx : 0 ≤ x)
    (hγ : 0 ≤ γ) (hg : γ ≤ 1) (hM : Measurable s) (hs : ∀ z, 0 ≤ s z) (hi : Integrable s ν)
    (δ : ℝ) :
    ∑ l, oneMass ν i l γ x δ s = beltMass ν m γ x δ s := by
  simp only [oneMass, mark_identity, integral_indicator (closed_belt δ).measurableSet]
  rw [← integral_finsetSum _ (fun l _ => (ratio_int i l hm hx hγ hg hM hs hi).integrableOn)]
  exact integral_congr_ae (ae_of_all _ fun z => sum_marked i hm hx γ hs z)

end Thermal.Stability.Rate.Leading.Belt
