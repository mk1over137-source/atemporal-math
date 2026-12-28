/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Assisted by OpenAI Codex.
-/
import Thermal.ExtendedIntegral
import Thermal.Chords
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Finite negative parts on a product of circles

The interaction is bounded below by a constant per pair. The tangent
line to the entropy at one gives the other integrable minorant.
-/

open MeasureTheory Real

noncomputable section

namespace Thermal.Extended

variable {n : ℕ}

/-- A lower bound using only the diameter of the unit circle. -/
def pairFloor (n : ℕ) := ∑ i : Fin n, ∑ _j ∈ Finset.Ioi i, -log 2

theorem pair_lower (x : Fin n → Circle) : pairFloor n ≤ pairSum x := by
  unfold pairFloor pairSum
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => neg_le_neg ?_
  rcases dist_nonneg (x := x i) (y := x j) |>.eq_or_lt with h | h
  · rw [← h, log_zero]
    exact log_nonneg (by norm_num)
  · apply log_le_log h
    change dist (x i : ℂ) (x j : ℂ) ≤ 2
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by simp; norm_num)

variable (ν : Measure Circle) [IsFiniteMeasure ν] {P : (Fin n → Circle) → ℝ}

/-- Neither the entropy nor the interaction can diverge towards minus infinity. -/
theorem circle_negative (hP : Measurable P) (hp : ∀ x, 0 ≤ P x)
    (h1 : ∫ x, P x ∂Measure.pi (fun _ : Fin n => ν) = 1) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    Integrable (fun x => max (-(P x * log (P x))) 0) μ ∧
    Integrable (fun x => max (-(P x * pairSum x)) 0) μ := by
  have hi := Integrable.of_integral_ne_zero (h1.trans_ne one_ne_zero)
  constructor
  · exact neg_integrable (hP.mul (measurable_log.comp hP)) (hi.sub (integrable_const 1))
      (ae_of_all _ fun x => self_sub_one_le_mul_log (hp x))
  · exact neg_integrable (hP.mul (by unfold pairSum; fun_prop)) (hi.mul_const (pairFloor n))
      (ae_of_all _ fun x => mul_le_mul_of_nonneg_left (pair_lower x) (hp x))

/-- Pass a finite circle inequality to the extended integrals under the same marginal. -/
theorem circle {γ A : ℝ} (hγ : 0 < γ) (hP : Measurable P) (hp : ∀ x, 0 ≤ P x)
    (h1 : ∫ x, P x ∂Measure.pi (fun _ : Fin n => ν) = 1)
    (hfin : let μ := Measure.pi (fun _ : Fin n => ν)
      Integrable (fun x => P x * log (P x)) μ → Integrable (fun x => P x * pairSum x) μ →
        A ≤ 2 * γ * (∫ x, P x * pairSum x ∂μ) + ∫ x, P x * log (P x) ∂μ) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    (A : EReal) ≤ ((2 * γ : ℝ) : EReal) * integral μ (fun x => P x * pairSum x) +
      integral μ (fun x => P x * log (P x)) := by
  obtain ⟨hJ, hH⟩ := circle_negative ν hP hp h1
  exact lift_bound (by positivity) (hP.mul (by unfold pairSum; fun_prop))
    (hP.mul (measurable_log.comp hP)) hH hJ hfin

end Thermal.Extended
