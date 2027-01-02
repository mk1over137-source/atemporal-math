/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateChordSplit

@[expose] public section

/-!
# Cancellation of the self and cross energies

At a distinguished coordinate the potential uses the other pole in the
denominator of the remaining ratio. The group uses the singleton pole.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius
open scoped ComplexConjugate

variable {a b : ℂ} {m : ℕ} {ν : Measure Circle} {x : Fin (m + 1) → Circle}

/-- One remaining chord factor before taking the power 2γ. -/
def crossFactor (a b : ℂ) (z w : Circle) : ℝ :=
  ‖1 - a * conj b‖ * dist z w / (‖1 - b * (z : ℂ)‖ * ‖1 - a * (w : ℂ)‖)

theorem crossFactor_nonneg (a b : ℂ) (z w : Circle) : 0 ≤ crossFactor a b z w :=
  div_nonneg (mul_nonneg (norm_nonneg _) dist_nonneg)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem pole_denom (ha : ‖a‖ < 1) (z : Circle) : 0 < ‖1 - a * (z : ℂ)‖ :=
  norm_pos_iff.mpr (denominator ha (Circle.norm_coe z).le)

theorem pole_dist (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : 0 < ‖1 - a * conj b‖ :=
  norm_pos_iff.mpr (denominator ha (by rw [Complex.norm_conj]; exact hb.le))

theorem crossFactor_pos (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) {z w : Circle} (h : z ≠ w) :
    0 < crossFactor a b z w :=
  div_pos (mul_pos (pole_dist ha hb) (dist_pos.mpr h))
    (mul_pos (pole_denom hb z) (pole_denom ha w))

theorem crossFactor_log (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) {z w : Circle} (h : z ≠ w) :
    log (crossFactor a b z w) =
      log ‖1 - a * conj b‖ + log (dist z w) -
        (log ‖1 - b * (z : ℂ)‖ + log ‖1 - a * (w : ℂ)‖) := by
  have hu := (pole_dist ha hb).ne'
  have hd := (dist_pos.mpr h).ne'
  have hz := (pole_denom hb z).ne'
  have hw := (pole_denom ha w).ne'
  rw [crossFactor, log_div (mul_ne_zero hu hd) (mul_ne_zero hz hw), log_mul hu hd, log_mul hz hw]

theorem first_ne_other (i : Fin (m + 1)) (hx : Function.Injective x) (j : Fin m) :
    x i ≠ others i x j := hx.ne (i.succAbove_ne j).symm

theorem crossFactor_sum (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (i : Fin (m + 1))
    (hx : Function.Injective x) :
    (∑ j, log (crossFactor a b (x i) (others i x j))) =
      m * log ‖1 - a * conj b‖ + (∑ j, log (dist (x i) (others i x j))) -
        (m * log ‖1 - b * (x i : ℂ)‖ + ∑ j, log ‖1 - a * (others i x j : ℂ)‖) := by
  simp only [crossFactor_log ha hb (first_ne_other i hx _), Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem kernel_log_sum (hb : ‖b‖ < 1) (y : Fin m → Circle) :
    (∑ j, log (K b (y j))) =
      m * log (1 - ‖b‖^2) - 2 * ∑ j, log ‖1 - b * (y j : ℂ)‖ := by
  simp only [log_K hb, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

variable [ν.IsHaarMeasure] (hν : ν.real Set.univ = 2 * π)

include hν

theorem pool_sum (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (i : Fin (m + 1))
    (x : Fin (m + 1) → Circle) :
    (∑ k, circlePotential ν (pool m a b) (x k)) =
      -log ‖1 - a * (x i : ℂ)‖ - m * log ‖1 - b * (x i : ℂ)‖ -
      (∑ j, log ‖1 - a * (others i x j : ℂ)‖) -
      m * ∑ j, log ‖1 - b * (others i x j : ℂ)‖ := by
  rw [Fin.sum_univ_succAbove _ i]
  simp only [pool_potential hν m ha hb, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum, others]
  ring

/-- Cancellation before inserting the temperature or taking exponentials. -/
theorem pool_cancel (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (i : Fin (m + 1))
    (hx : Function.Injective x) :
    -pairing ν (pool m a b) (pool m a b) - 2 * pairSum x +
        2 * ∑ k, circlePotential ν (pool m a b) (x k) =
      -2 * pairSum (others i x) + log (K a (x i)) +
        m * (∑ j, log (K b (others i x j))) +
        2 * ∑ j, log (crossFactor a b (x i) (others i x j)) := by
  rw [pool_energy hν m ha hb, pool_sum hν ha hb i, pairSum_split i x, log_K ha,
    kernel_log_sum hb, crossFactor_sum ha hb i hx]
  ring

end Thermal.Stability.Rate
