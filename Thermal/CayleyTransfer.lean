/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.CayleyEnergy

@[expose] public section

/-!
# The finite-integral free energy under Cayley transfer

The lower bound on the line now needs only its counterpart on the circle.
No Jacobian change laws are assumed. The earlier static theorem supplies
the self-energy integrability and the branch above inverse temperature two.
-/

open MeasureTheory LogGas Real
open scoped ENNReal

noncomputable section

namespace Thermal.Cayley

variable {n : ℕ} {P : (Fin n → ℝ) → ℝ} {ρ : ℝ → ℝ}

/-- The admissible class on the line for finite joint entropy and interaction. -/
structure LineData (P : (Fin n → ℝ) → ℝ) (ρ : ℝ → ℝ) : Prop where
  size : 0 < n
  law : Measurable P
  nonneg : ∀ x, 0 ≤ P x
  mass : ∫ x, P x ∂Measure.pi (fun _ => volume) = 1
  measurable : Measurable ρ
  positive : ∀ x, 0 ≤ ρ x
  marginal : HasSummedMarginal (Measure.pi fun _ : Fin n => volume) volume P ρ
  moment : Integrable fun x => ρ x * log (1 + |x|)
  entropy : Integrable fun x => ρ x * log⁺ (ρ x)
  finiteJ : Integrable (fun x => P x * log (P x)) (Measure.pi fun _ => volume)
  finiteH : Integrable (fun x => P x * pairSum x) (Measure.pi fun _ => volume)

namespace LineData

variable (h : LineData P ρ)
include h

theorem prob :
    IsProbabilityMeasure ((Measure.pi fun _ : Fin n => volume).withDensity
      fun x => ENNReal.ofReal (P x)) := by
  have hi : Integrable P (Measure.pi fun _ => volume) :=
    Integrable.of_integral_ne_zero (by rw [h.mass]; exact one_ne_zero)
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h.nonneg), h.mass, ENNReal.ofReal_one]

theorem intensity : ∫ x, ρ x = n := by
  have hp := h.prob
  have hm := h.marginal
  unfold HasSummedMarginal at hm
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h.positive)
    h.measurable.aestronglyMeasurable]
  have he := congrArg (fun μ : Measure ℝ => μ Set.univ) hm
  simp only [sum_apply, Measure.map_apply (measurable_pi_apply _)
    MeasurableSet.univ, Set.preimage_univ, measure_univ, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at he
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at he
  exact he ▸ ENNReal.toReal_natCast n

theorem integrable : Integrable ρ :=
  Integrable.of_integral_ne_zero (by rw [h.intensity]; exact Nat.cast_ne_zero.mpr h.size.ne')

theorem static :
    Integrable (fun x => ρ x * log (ρ x)) ∧
    Integrable (fun z : ℝ × ℝ => ρ z.1 * ρ z.2 * log |z.1 - z.2|) ∧
    -(∫ x, ρ x * log (ρ x)) - n * log (2 * π) ≤
      2 * (∫ x, P x * pairSum x ∂Measure.pi (fun _ => volume)) -
      ∫ x, ∫ y, ρ x * ρ y * -log |x - y| := by
  let μ := Measure.pi fun _ : Fin n => (volume : Measure ℝ)
  let Q := μ.withDensity fun x => ENNReal.ofReal (P x)
  have hp : IsProbabilityMeasure Q := h.prob
  have hd : ∀ᵐ x ∂Q, ∀ i j, i ≠ j → x i ≠ x j := by
    refine (ae_withDensity_iff h.law.ennreal_ofReal).mpr ?_
    filter_upwards [distinct_ae volume] with x hx using fun _ i j hij => hx.ne hij
  have he (x : Fin n → ℝ) :
      (∑ i, ∑ j ∈ Finset.univ.erase i, -log |x i - x j|) = 2 * pairSum x := by
    simpa only [Real.dist_eq] using ordered_sum x
  have hi : Integrable (fun x => ∑ i, ∑ j ∈ Finset.univ.erase i, -log |x i - x j|) Q := by
    rw [integrable_withDensity_iff_integrable_smul' h.law.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [he, ENNReal.toReal_ofReal (h.nonneg _), smul_eq_mul, mul_left_comm _ (2 : ℝ)]
    exact h.finiteH.const_mul 2
  obtain ⟨hs, hd', hb⟩ := theoremL_line h.size h.measurable h.positive h.intensity h.moment
    h.entropy Q h.marginal hd hi
  refine ⟨hs, hd', ?_⟩
  rw [integral_withDensity_eq_integral_toReal_smul h.law.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hb
  simp only [he, ENNReal.toReal_ofReal (h.nonneg _), smul_eq_mul, mul_left_comm _ (2 : ℝ),
    integral_const_mul] at hb
  exact hb

theorem joint_mass : ∫ z, joint P z ∂Measure.pi (fun _ => angle) = 1 := by
  rw [configuration_change.integral (measurable_joint h.law)]
  simpa only [pull_joint] using h.mass

/-- Both entropies and the interaction remain integrable. The complete
free-energy deficit is unchanged under the coordinate map at every exponent. -/
theorem transfer (γ : ℝ) :
    let μ := Measure.pi fun _ : Fin n => angle
    let μₙ := Measure.pi fun _ : Fin n => (volume : Measure ℝ)
    Integrable (fun z => joint P z * log (joint P z)) μ ∧
    Integrable (fun z => joint P z * pairSum z) μ ∧
    Integrable (fun z => density ρ z * log (density ρ z)) angle ∧
    2 * γ * (∫ z, joint P z * pairSum z ∂μ) + (∫ z, joint P z * log (joint P z) ∂μ) -
      (γ * (∫ z, density ρ z * circlePotential angle (density ρ) z ∂angle) +
       (1 - γ) * (∫ z, density ρ z * log (density ρ z) ∂angle)) =
    2 * γ * (∫ x, P x * pairSum x ∂μₙ) + (∫ x, P x * log (P x) ∂μₙ) -
      (γ * (∫ x, ∫ y, ρ x * ρ y * -log |x - y|) + (1 - γ) * (∫ x, ρ x * log (ρ x))) := by
  have ha := integrable_log_jac h.measurable h.positive h.integrable h.moment
  have hm : Measurable (fun x => log (jac x)) := measurable_log.comp measurable_jac
  have hc := h.marginal.integrate h.law h.nonneg h.measurable h.positive hm ha
  simp only [← log_det] at hc
  obtain ⟨hs, hd, -⟩ := h.static
  obtain ⟨hS, eS⟩ := point_change.entropy (measurable_density h.measurable) (pull_density ρ) hs ha
  obtain ⟨hJ, eJ⟩ := configuration_change.entropy (measurable_joint h.law) (pull_joint P)
    h.finiteJ hc.1
  obtain ⟨hH, eH⟩ := pairs h.law h.finiteH hc.1
  have eD := self_energy h.measurable h.integrable ha hd
  rw [h.intensity] at eD
  rw [hc.2] at eH eJ
  refine ⟨hJ, hH, hS, ?_⟩
  simp only [mul_comm (2 : ℝ) γ, mul_assoc γ 2]
  exact change_of_variables eH eD eS eJ γ

/-- Any bound for the actual transported law gives the same bound on the line. -/
theorem line_of_circle {γ C : ℝ}
    (hc : let μ := Measure.pi fun _ : Fin n => angle
      γ * (∫ z, density ρ z * circlePotential angle (density ρ) z ∂angle) +
          (1 - γ) * (∫ z, density ρ z * log (density ρ z) ∂angle) - C ≤
        2 * γ * (∫ z, joint P z * pairSum z ∂μ) + ∫ z, joint P z * log (joint P z) ∂μ) :
    let μₙ := Measure.pi fun _ : Fin n => (volume : Measure ℝ)
    γ * (∫ x, ∫ y, ρ x * ρ y * -log |x - y|) + (1 - γ) * (∫ x, ρ x * log (ρ x)) - C ≤
      2 * γ * (∫ x, P x * pairSum x ∂μₙ) + ∫ x, P x * log (P x) ∂μₙ := by
  have he := (h.transfer γ).2.2.2
  dsimp only at hc ⊢
  linarith only [hc, he]

end LineData

end Thermal.Cayley
