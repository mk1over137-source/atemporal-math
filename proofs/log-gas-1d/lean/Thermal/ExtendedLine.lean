/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Assisted by OpenAI Codex.
-/
import Thermal.ExtendedCircle
import Thermal.CayleyEnergy

/-!
# Finite negative parts on the line

The product Cayley Jacobian is an integrable reference density. Its
logarithm is integrable against the joint law by the marginal condition.
The same correction controls both the entropy and the pair interaction.
-/

open MeasureTheory Real Thermal.Cayley
open scoped ENNReal

noncomputable section

namespace Thermal.Extended

variable {n : ℕ} {P : (Fin n → ℝ) → ℝ} {ρ : ℝ → ℝ}

private theorem marginal_finite (hi : Integrable P (Measure.pi fun _ => volume))
    (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (hm : HasSummedMarginal (Measure.pi fun _ : Fin n => volume) volume P ρ) :
    Integrable ρ := by
  have := isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  have h : IsFiniteMeasure (volume.withDensity fun x => ENNReal.ofReal (ρ x)) := by
    unfold HasSummedMarginal at hm
    rw [← hm]
    infer_instance
  apply (lintegral_ofReal_ne_top_iff_integrable hρ.aestronglyMeasurable (ae_of_all _ h0)).mp
  simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using
    measure_ne_top (volume.withDensity fun x => ENNReal.ofReal (ρ x)) Set.univ

private theorem entropy_lower {p d : ℝ} (hp : 0 ≤ p) (hd : 0 < d) :
    p * log d + p - d ≤ p * log p := by
  rcases hp.eq_or_lt with h | h
  · rw [← h]
    simpa using hd.le
  have h' := mul_le_mul_of_nonneg_left (self_sub_one_le_mul_log (div_nonneg hp hd.le)) hd.le
  rw [mul_sub, mul_one, mul_div_cancel₀ _ hd.ne', ← mul_assoc, mul_div_cancel₀ _ hd.ne',
    log_div h.ne' hd.ne', mul_sub] at h'
  linarith only [h']

private theorem jacobian_finite (hP : Measurable P) (hp : ∀ x, 0 ≤ P x)
    (hi : Integrable P (Measure.pi fun _ => volume))
    (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (hm : HasSummedMarginal (Measure.pi fun _ : Fin n => volume) volume P ρ)
    (hmom : Integrable fun x => ρ x * log (1 + |x|)) :
    Integrable (fun x => P x * log (det x)) (Measure.pi fun _ => volume) := by
  have hj := integrable_log_jac hρ h0 (marginal_finite hi hρ h0 hm) hmom
  have hJ := (hm.integrate hP hp hρ h0 (measurable_log.comp measurable_jac) hj).1
  simpa only [log_det, Function.comp_apply] using hJ

/-- Both negative parts are controlled by a finite logarithmic moment of
the summed marginal. No entropy bound on the marginal is used here. -/
theorem line_negative (hP : Measurable P) (hp : ∀ x, 0 ≤ P x)
    (h1 : ∫ x, P x ∂Measure.pi (fun _ => volume) = 1)
    (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (hm : HasSummedMarginal (Measure.pi fun _ : Fin n => volume) volume P ρ)
    (hmom : Integrable fun x => ρ x * log (1 + |x|)) :
    let μ := Measure.pi fun _ : Fin n => (volume : Measure ℝ)
    Integrable (fun x => max (-(P x * log (P x))) 0) μ ∧
    Integrable (fun x => max (-(P x * pairSum x)) 0) μ := by
  have hi := Integrable.of_integral_ne_zero (h1.trans_ne one_ne_zero)
  have hc := jacobian_finite hP hp hi hρ h0 hm hmom
  constructor
  · have hd : Integrable det (Measure.pi fun _ : Fin n => volume) :=
      Integrable.fintype_prod (f := fun _ => jac) (fun _ => integrable_jac)
    exact neg_integrable (hP.mul (measurable_log.comp hP)) ((hc.add hi).sub hd)
      (ae_of_all _ fun x => entropy_lower (hp x) (det_pos x))
  · apply neg_integrable (hP.mul (by unfold pairSum; fun_prop))
      ((hi.mul_const (pairFloor n)).add (hc.const_mul (((n : ℝ) - 1) / 2)))
    filter_upwards [distinct_ae volume] with x hx
    change P x * pairFloor n + ((n : ℝ) - 1) / 2 * (P x * log (det x)) ≤ P x * pairSum x
    rw [mul_left_comm (((n : ℝ) - 1) / 2), ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hp x)
    linarith only [pair_lower (points x), pairSum_points hx]

/-- Lift any finite line estimate for this pair of densities. -/
theorem line {γ A : ℝ} (hγ : 0 < γ) (hP : Measurable P) (hp : ∀ x, 0 ≤ P x)
    (h1 : ∫ x, P x ∂Measure.pi (fun _ => volume) = 1)
    (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (hm : HasSummedMarginal (Measure.pi fun _ : Fin n => volume) volume P ρ)
    (hmom : Integrable fun x => ρ x * log (1 + |x|))
    (hfin : let μ := Measure.pi fun _ : Fin n => (volume : Measure ℝ)
      Integrable (fun x => P x * log (P x)) μ → Integrable (fun x => P x * pairSum x) μ →
        A ≤ 2 * γ * (∫ x, P x * pairSum x ∂μ) + ∫ x, P x * log (P x) ∂μ) :
    let μ := Measure.pi fun _ : Fin n => (volume : Measure ℝ)
    (A : EReal) ≤ ((2 * γ : ℝ) : EReal) * integral μ (fun x => P x * pairSum x) +
      integral μ (fun x => P x * log (P x)) := by
  obtain ⟨hJ, hH⟩ := line_negative hP hp h1 hρ h0 hm hmom
  exact lift_bound (by positivity) (hP.mul (by unfold pairSum; fun_prop))
    (hP.mul (measurable_log.comp hP)) hH hJ hfin

end Thermal.Extended
