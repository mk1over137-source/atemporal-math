/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCore

@[expose] public section

/-!
# One-point and two-point moments for the retained core

The complex first moment is the conjugate disk parameter. Only a pair
of labels consisting of the singleton and one group member is used.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius
open scoped ComplexConjugate

theorem integral_law {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure X) {f : X → ℝ} (hf : Measurable f) (hp : ∀ x, 0 ≤ f x)
    (g : X → E) : (∫ x, g x ∂law μ f) = ∫ x, f x • g x ∂μ := by
  rw [law, integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _)]

theorem chord_square (z w : Circle) :
    dist z w ^ 2 = 2 - 2 * ((z : ℂ) * conj (w : ℂ)).re := by
  change dist (z : ℂ) (w : ℂ) ^ 2 = _
  rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Circle.norm_coe, Circle.norm_coe]
  ring

theorem chord_loss (z w : Circle) :
    1 - chordSq z w = (1 + ((z : ℂ) * conj (w : ℂ)).re) / 2 := by
  rw [chordSq, chord_square]
  ring

variable {ν : Measure Circle} [ν.IsHaarMeasure] (hν : ν.real Set.univ = 2 * π)
  {a b : ℂ} {m : ℕ} {γ : ℝ}

include hν

theorem poissonP_first (ha : ‖a‖ < 1) :
    (∫ z, (z : ℂ) ∂law ν (poissonP a)) = conj a := by
  have h := kernel_moment ν hν ha 1
  simp only [pow_one] at h
  rw [integral_law ν (poissonP_continuous ha).measurable (fun z => (poissonP_pos ha z).le)]
  simp_rw [poissonP, mul_smul, integral_smul, h, inv_smul_smul₀ two_pi_pos.ne']

theorem poissonP_square (ha : ‖a‖ < 1) (w : Circle) :
    (∫ z, dist z w ^ 2 ∂law ν (poissonP a)) =
      2 - 2 * (conj a * conj (w : ℂ)).re := by
  let _ := poissonP_probability ν hν ha
  have hc : Continuous (fun z : Circle => (z : ℂ) * conj (w : ℂ)) := by fun_prop
  have hi := hc.integrable_of_hasCompactSupport (μ := law ν (poissonP a))
    (HasCompactSupport.of_compactSpace _)
  have hr : (∫ z, ((z : ℂ) * conj (w : ℂ)).re ∂law ν (poissonP a)) =
      (∫ z, (z : ℂ) * conj (w : ℂ) ∂law ν (poissonP a)).re := integral_re hi
  have hir : Integrable (fun z : Circle => ((z : ℂ) * conj (w : ℂ)).re) (law ν (poissonP a)) := hi.re
  simp_rw [chord_square]
  rw [integral_sub (integrable_const _) (hir.const_mul _), integral_const,
    probReal_univ, one_smul, integral_const_mul, hr, integral_mul_const, poissonP_first hν ha]

theorem poissonP_pair (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    (∫ t, 1 - chordSq t.1 t.2 ∂(law ν (poissonP a)).prod (law ν (poissonP b))) =
      (1 + (conj a * b).re) / 2 := by
  let _ := poissonP_probability ν hν ha
  let _ := poissonP_probability ν hν hb
  let μ := (law ν (poissonP a)).prod (law ν (poissonP b))
  let f := fun t : Circle × Circle => (t.1 : ℂ) * conj (t.2 : ℂ)
  have hc : Continuous f := by unfold f; fun_prop
  have hi := hc.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hir : Integrable (fun t => (f t).re) μ := hi.re
  have hr : (∫ t, (f t).re ∂μ) = (∫ t, f t ∂μ).re := integral_re hi
  have he : (∫ t, f t ∂μ) = conj a * b := by
    unfold μ f
    rw [integral_prod_mul (fun z : Circle => (z : ℂ)) (fun w : Circle => conj (w : ℂ)),
      integral_conj, poissonP_first hν ha, poissonP_first hν hb, starRingEnd_self_apply]
  simp_rw [chord_loss]
  change (∫ t, (1 + (f t).re) / 2 ∂μ) = _
  rw [integral_div, integral_add (integrable_const _) hir, integral_const, probReal_univ,
    one_smul, hr, he]

theorem joint_chord (i : Fin (m + 1)) (j : Fin m) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (hγ : 0 ≤ γ) :
    (∫ x, 1 - chordSq (x i) (others i x j) ∂law (Measure.pi fun _ => ν) (joint i a hb γ)) =
      (1 + (conj a * b).re) / 2 := by
  have h := poissonP_pair hν ha hb
  have hc : Continuous (fun t : Circle × Circle => 1 - chordSq t.1 t.2) := by
    unfold chordSq
    fun_prop
  rw [← joint_pair ν hν i j ha hb hγ, integral_map
    ((measurable_pi_apply i).prodMk (measurable_pi_apply (i.succAbove j))).aemeasurable
    hc.aestronglyMeasurable] at h
  exact h

theorem joint_opposite_chord (i : Fin (m + 1)) (j : Fin m) (ha : ‖a‖ < 1)
    (hγ : 0 ≤ γ) :
    (∫ x, 1 - chordSq (x i) (others i x j)
      ∂law (Measure.pi fun _ => ν) (joint i a (b := -a) (by rwa [norm_neg]) γ)) =
      (1 - ‖a‖ ^ 2) / 2 := by
  have hb : ‖-a‖ < 1 := by rwa [norm_neg]
  rw [joint_chord hν i j ha hb hγ, mul_neg, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.neg_re, Complex.ofReal_re, sub_eq_add_neg]

theorem joint_square_first (i : Fin (m + 1)) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hγ : 0 ≤ γ) :
    (∫ x, dist (x i) 1 ^ 2 ∂law (Measure.pi fun _ => ν) (joint i a hb γ)) = 2 * (1 - a.re) := by
  have hc : Continuous (fun z : Circle => dist z 1 ^ 2) := by fun_prop
  have h := poissonP_square hν ha 1
  rw [← joint_first ν hν i ha hb hγ, coord,
    integral_map (measurable_pi_apply i).aemeasurable hc.aestronglyMeasurable,
    Circle.coe_one, map_one, mul_one, Complex.conj_re] at h
  rw [h]
  ring

theorem joint_square_other (i : Fin (m + 1)) (j : Fin m)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hγ : 0 ≤ γ) :
    (∫ x, dist (others i x j) (-1) ^ 2 ∂law (Measure.pi fun _ => ν) (joint i a hb γ)) =
      2 * (1 + b.re) := by
  have hc : Continuous (fun z : Circle => dist z (-1) ^ 2) := by fun_prop
  have h := poissonP_square hν hb (-1)
  rw [← joint_other ν hν i j ha hb hγ, coord,
    integral_map (measurable_pi_apply (i.succAbove j)).aemeasurable hc.aestronglyMeasurable,
    Circle.coe_neg, Circle.coe_one, map_neg, map_one, mul_neg, mul_one,
    Complex.neg_re, Complex.conj_re] at h
  unfold others
  rw [h]
  ring

end Thermal.Stability.Rate
