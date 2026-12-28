/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
-/
import Thermal.EqualGibbsGap
import Thermal.EqualRational
import Thermal.EqualFields

/-!
# Endpoint saturation for arbitrary finite lists of disk parameters
-/

open MeasureTheory Real
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Mobius

open Poisson

variable {n : ℕ} {s : ℝ} {a : Fin n → ℂ} {t : ℕ → ℂ}

private theorem exp_angle (n : ℕ) :
    exp (angleCost n 1) = (2 * π)^n * (n.factorial : ℝ) := by
  have h := dysonCost_one n
  simp only [dysonCost, sub_self, zero_mul, add_zero] at h
  rw [h, exp_add, exp_log (by positivity), exp_natCast_mul, exp_log two_pi_pos]

private theorem exp_cost (ha : ∀ i, ‖a i‖ < 1)
    (he : ∀ k, t k = (∑ i, a i ^ (k+1)) / ((k:ℂ)+1)) (hs : 0 < s) :
    let b := fun i => a i * (exp (-s) : ℂ)
    exp (fourierCost t s) = (∏ i, ∏ j, ‖1 - b i * conj (b j)‖)⁻¹ := by
  rw [many_cost ha he hs]
  simp only [exp_sum, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  rw [exp_neg, exp_log (norm_pos_iff.mpr (denominator (inside (ha i) hs)
    (by rw [Complex.norm_conj]; exact (inside (ha j) hs).le)))]

private theorem exp_potential (ha : ∀ i, ‖a i‖ < 1)
    (he : ∀ k, t k = (∑ i, a i ^ (k+1)) / ((k:ℂ)+1)) (hs : 0 < s) (z : Circle) :
    exp (2 * V t s z) = ∏ j, (‖1 - a j * (exp (-s) : ℂ) * (z : ℂ)‖^2)⁻¹ := by
  rw [many_V ha he hs, Finset.mul_sum, exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [mul_neg, exp_neg, two_mul, exp_add, exp_log (norm_pos_iff.mpr
    (denominator (inside (ha j) hs) (Circle.norm_coe z).le)), sq]

/-- The endpoint has zero gap for every choice of the poles, with repetition. -/
theorem many_gap (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real Set.univ = 2 * π)
    {n : ℕ} (hn : 0 < n) {a : Fin n → ℂ} (ha : ∀ i, ‖a i‖ < 1) {t : ℕ → ℂ}
    (he : ∀ k, t k = (∑ i, a i ^ (k+1)) / ((k:ℂ)+1)) : Poisson.ZeroGap ν n 1 t := by
  intro s hs
  let b := fun i => a i * (exp (-s) : ℂ)
  have hb (i) : ‖b i‖ < 1 := inside (ha i) hs
  have hp (z : Circle) : 0 < p n t s z := by
    rw [many_p hn ha he hs]
    refine div_pos (Finset.sum_pos (fun i _ => K_pos (hb i) z) ?_) (by positivity)
    exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hi := Rational.integral ν hν b hb
  rw [← exp_angle, ← exp_cost ha he hs] at hi
  rw [partition_scale (Weighted.continuous_weight zero_le_one).measurable
    chordProduct_nonneg hp]
  simp only [sub_self, rpow_zero, mul_one, rpow_two, exp_potential ha he hs, one_mul]
  rw [hi, exp_neg, inv_mul_cancel_left₀ (exp_pos _).ne', log_exp, sub_self]

end Thermal.Mobius
